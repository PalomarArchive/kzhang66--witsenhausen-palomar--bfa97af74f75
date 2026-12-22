module

public import Bridge.Model
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-! Section 3.1. Streams of bits encode receivers, best responses and the objective. -/

open MeasureTheory ProbabilityTheory Set Filter Topology

set_option autoImplicit false

noncomputable section

namespace Witsenhausen.Bridge

open Wits.Gaussian Wits.Search

variable (p : Parameters)

theorem fraction_sum (b : Stream) (n : ℕ) :
    fraction b n = ∑ l ∈ Finset.range n, if b l then (1 / 2 : ℝ) ^ (l + 1) else 0 := by
  induction n with
  | zero => simp [fraction, rank]
  | succ n ih =>
    rw [fraction_step, Finset.sum_range_succ, ih]
    cases b n <;> simp

theorem digit_eq (b : Stream) : digitValue b = value b := by
  have hs : Summable fun l : ℕ => if b l then (1 / 2 : ℝ) ^ (l + 1) else 0 := by
    refine Summable.of_nonneg_of_le (fun l => ?_) (fun l => ?_)
      ((summable_nat_add_iff 1).mpr summable_geometric_two)
    · split <;> positivity
    · split
      · exact le_rfl
      · positivity
  have h := hs.hasSum.tendsto_sum_nat
  have h' : Tendsto (coeff b) atTop (𝓝 (digitValue b)) := by
    unfold digitValue
    refine (tendsto_const_nhds.sub (h.const_mul 2)).congr fun n => ?_
    rw [Wits.Search.coeff, fraction_sum]
  exact tendsto_nhds_unique h' (value_lim b)

theorem row_eq_strand (r : Stream) (v : Bool) (j : ℕ) : bitRow r v j = strand r v j := rfl

theorem encodedDensity_eq (σ : ℝ) (r : Stream) : encodedDensity σ r = P σ (profile r) := by
  funext y
  have hs : Summable fun n => terms σ (profile r) n * y ^ n := by
    have h := (series σ (profile r)).hasFPowerSeriesOnBall (by rw [series_radius]; simp)
    have h' := h.hasSum (y := y) (by rw [series_radius]; simp)
    refine h'.summable.congr fun n => ?_
    exact FormalMultilinearSeries.ofScalars_apply_eq _ _ n
  rw [P_sum, hs.tsum_eq_zero_add]
  simp only [terms, pow_zero, mul_one]
  unfold encodedDensity
  congr 1
  refine tsum_congr fun j => ?_
  rw [digit_eq]
  rfl

theorem encodedReceiver_eq (r : Stream) : encodedReceiver p.σ r = p.d r := by
  funext y
  unfold encodedReceiver
  rw [encodedDensity_eq]
  rfl

theorem minimizes_iff (h : ℝ → ℝ) (x v : ℝ) :
    MinimizesAt p.k h x v ↔ Wits.Opt (p.k ^ 2) (R h) x v := Iff.rfl

theorem last_iff (h : ℝ → ℝ) (x v : ℝ) :
    IsGreatest {v | MinimizesAt p.k h x v} v ↔ Wits.Last (p.k ^ 2) (R h) x v := Iff.rfl

theorem encodedSignal_eq (r : Stream) : encodedSignal p.k p.σ r = p.T r := by
  funext x
  unfold encodedSignal
  rw [encodedReceiver_eq]
  exact ((last_iff p _ x _).mpr (p.signal_last r x)).csSup_eq

theorem minCost_of_minimizes {k : ℝ} {h : ℝ → ℝ} {x v : ℝ} (hv : MinimizesAt k h x v) :
    minCost k h x = rowCost k h x v :=
  IsLeast.csInf_eq ⟨mem_range_self v, by rintro _ ⟨w, rfl⟩; exact hv w⟩

theorem minCost_decoded (r : Stream) (x : ℝ) :
    minCost p.k (p.d r) x = Wits.row (p.k ^ 2) (R (p.d r)) x (p.T r x) :=
  minCost_of_minimizes (p.signal_last r x).1

theorem gap_eq (r : Stream) (x v : ℝ) :
    Witsenhausen.excess p.k (encodedReceiver p.σ r) x v = p.gap r x v := by
  unfold Witsenhausen.excess
  rw [encodedReceiver_eq, minCost_decoded]
  rfl

theorem prescribed_eq (r : Stream) (j : ℕ) :
    prescribedValue p.k p.σ r j (p.x j) = p.family.tests.V r j := by
  unfold prescribedValue
  rw [digit_eq]
  rfl

theorem objective_eq (r : Stream) : objective p.k p.σ p.x r = p.F r := by
  unfold objective
  simp only [prescribed_eq p, gap_eq p]
  simp only [encodedReceiver_eq p, minCost_decoded p]
  rfl

theorem universal_comparison (k σ : ℝ) (hk : 0 < k) (hσ : 0 < σ) (x : ℕ → ℝ) :
    (∀ r, Admissible σ (encodedSignal k σ r) (encodedReceiver σ r) ∧
      optimalCost k σ ≤ cost k σ (encodedSignal k σ r) (encodedReceiver σ r) ∧
      cost k σ (encodedSignal k σ r) (encodedReceiver σ r) ≤ objective k σ x r) ∧
    (∀ s h, Admissible σ s h → ∃ r, objective k σ x r ≤ cost k σ s h) ∧
    sInf (range (objective k σ x)) = optimalCost k σ := by
  let p : Parameters := ⟨k, σ, hk, hσ, x⟩
  obtain ⟨h1, h2, h3⟩ := p.lemma_4_2
  have e (r) : objective k σ x r = p.F r := objective_eq p r
  have e' : objective k σ x = p.F := funext e
  have d (r) : encodedReceiver σ r = p.d r := encodedReceiver_eq p r
  have t (r) : encodedSignal k σ r = p.T r := encodedSignal_eq p r
  have o : optimalCost k σ = p.optimum := optimal_eq p
  rw [e', o]
  refine ⟨fun r => ?_, fun s h ha => h2 s h ((admissible_iff p).mp ha), h3⟩
  rw [d, t]
  exact ⟨(admissible_iff p).mpr (p.decoded r).1, (h1 r).2, (h1 r).1⟩

/-- The order on streams used by the library is the lexicographic order. -/
theorem before_iff (r t : Stream) : Before r t ↔ toLex r ≤ toLex t := by
  have lt {r t : Stream} {i : ℕ} (he : ∀ j < i, r j = t j) (hi : r i < t i) :
      ∀ n, (n ≤ i → rank r n = rank t n) ∧ (i < n → rank r n < rank t n) := by
    have h1 : ∀ n ≤ i, rank r n = rank t n := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro hn
        rw [rank, rank, ih (by omega), he n (by omega)]
    have hb : r i = false ∧ t i = true := by
      revert hi
      cases r i <;> cases t i <;> decide
    intro n
    refine ⟨h1 n, ?_⟩
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hn) with rfl | hlt
      · rw [rank, rank, h1 i le_rfl, hb.1, hb.2]
        simp
      · have := ih hlt
        rw [rank, rank]
        have h2 : (r n).toNat ≤ 1 := Bool.toNat_le _
        omega
  constructor
  · intro h
    by_contra hc
    obtain ⟨i, he, hi⟩ := not_le.mp hc
    exact absurd (h (i + 1)) (not_le.mpr ((lt he hi (i + 1)).2 (Nat.lt_succ_self i)))
  · intro h n
    rcases eq_or_lt_of_le h with h | h
    · rw [show r = t from toLex.injective h]
    · obtain ⟨i, he, hi⟩ := h
      rcases le_or_gt n i with hn | hn
      · exact ((lt he hi n).1 hn).le
      · exact ((lt he hi n).2 hn).le

end Witsenhausen.Bridge

end

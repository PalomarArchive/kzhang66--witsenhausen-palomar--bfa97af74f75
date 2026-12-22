/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OracleRaw

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Oracle
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

open RationalOrder
variable {a : Plant} {p : Parameters}
def shift (a : Plant) := div (plus (lit 2) (prod (lit 2) (plus a.s (lit 1)))) a.k a.hk
def mark (a : Plant) (m N n : ℕ) (s : Bits) (j : ℕ) :=
  if selected m N j then
    prod (plus (prod (lit 2) (mag (lit (atIndex j)))) (shift a)) (lit (digit s true N j)) (1/(n+1))
  else 0
noncomputable def patch (a : Plant) (m N n : ℕ) (s : Bits) (S : ℝ → ℝ) :=
  write states (mark a m N n s) S N

theorem shift_ok (h : Matches a p) : Valid (shift a) p.D :=
  (two.add (two.mul (h.s.add unity))).quotient h.k a.hk

theorem mark_ok (h : Matches a p) {m N j : ℕ} (n : ℕ)
    (hj : p.orderedModel.includedAt m N j) (s : Bits) :
    |(mark a m N n s j:ℝ)-p.orderedModel.family.tests.V (trunc (2*N^2) s) j| ≤ mesh n := by
  have he := (((two.mul (const_ok (atIndex j)).absolute).add (shift_ok h)).mul
    (const_ok (digit s true N j))).ok (by positivity : (0:ℚ) < 1/(n+1))
  rw [digit_cast s true hj.1,Rat.cast_div,Rat.cast_one,Rat.cast_add,Rat.cast_natCast,
    Rat.cast_one] at he
  rw [mark,if_pos ((selected_iff p _ _ _).mpr hj)]
  exact he

theorem label_bd (h : Matches a p) (m N n : ℕ) (s : Bits) (j : ℕ) :
    |(mark a m N n s j:ℝ)| ≤ 2*|p.orderedModel.x j|+p.orderedModel.D+1 := by
  by_cases hj : p.orderedModel.includedAt m N j
  · have hu := mark_ok h n hj s
    have hl : mesh n ≤ 1 := by unfold mesh; rw [div_le_iff₀ (by positivity)];linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith only [hu,hl,p.orderedModel.prescribed_bound (trunc (2*N^2) s) j,
      abs_sub_abs_le_abs_sub (mark a m N n s j:ℝ) (p.orderedModel.family.tests.V (trunc (2*N^2) s) j)]
  have hd : 0 < p.orderedModel.D := p.orderedModel.family.hd
  rw [mark,if_neg (mt (selected_iff p _ _ _).mp hj),Rat.cast_zero,abs_zero]
  positivity

theorem label_est (h : Matches a p) {m N n j : ℕ} {τ : ℝ}
    (hm : p.orderedModel.D+1 ≤ (m:ℝ)/8) (hn : p.orderedModel.modulus m * mesh n ≤ τ)
    (ht : p.orderedModel.modulus m * m * (1/2:ℝ)^N ≤ τ) (hj : p.orderedModel.includedAt m N j)
    {r s : Bits} (hrs : rank r (2*N^2) = rank s (2*N^2)) :
    |(mark a m N n s j:ℝ)| ≤ (m:ℝ)/2 ∧
    |p.orderedModel.family.tests.V r j| ≤ (m:ℝ)/2 ∧
    p.orderedModel.modulus m * |(mark a m N n s j:ℝ)-p.orderedModel.family.tests.V r j| ≤ 2*τ := by
  refine ⟨by linarith [label_bd h m N n s j,hj.2,abs_nonneg (p.orderedModel.x j)],
    by linarith [p.orderedModel.prescribed_bound r j,hj.2,abs_nonneg (p.orderedModel.x j)],?_⟩
  have hp : 0 ≤ p.orderedModel.modulus m := zero_le_one.trans (p.orderedModel.modulus_one m)
  have h0 := square_error ((rank_trunc s (2*N^2)).trans hrs.symm) hj.1 true
  have ha : p.orderedModel.family.tests.A j ≤ (m:ℝ)/2 := by
    change 2*|p.orderedModel.x j|+p.orderedModel.D ≤ (m:ℝ)/2
    linarith [hj.2,abs_nonneg (p.orderedModel.x j)]
  have h1 : |p.orderedModel.family.tests.V (trunc (2*N^2) s) j-p.orderedModel.family.tests.V r j| ≤ (m:ℝ)*(1/2:ℝ)^N := by
    rw [Tests.V,Tests.V,← mul_sub,abs_mul,abs_of_pos (p.orderedModel.family.tests.pos j)]
    exact (mul_le_mul ha h0 (abs_nonneg _) (by positivity)).trans (by linarith)
  apply le_trans (mul_le_mul_of_nonneg_left
    ((abs_sub_le _ _ _).trans (add_le_add (mark_ok h n hj s) h1)) hp)
  linarith only [hn,ht]

theorem price_est (h : Matches a p) {m N n j : ℕ} {τ : ℝ}
    (hm : p.orderedModel.D+1 ≤ (m:ℝ)/8) (hn : p.orderedModel.modulus m * mesh n ≤ τ)
    (ht : p.orderedModel.modulus m * m * (1/2:ℝ)^N ≤ τ) (hj : p.orderedModel.includedAt m N j)
    {r s : Bits} (hrs : rank r (2*N^2) = rank s (2*N^2))
    {d A S : ℝ → ℝ} (hd : Observation p.orderedModel.σ m N τ r d)
    (ha : p.orderedModel.StateData m τ r d A S)
    (qv : ℚ) (h1 : |(qv:ℝ) - row (p.orderedModel.k^2) (R d) (p.orderedModel.x j) (mark a m N n s j)| ≤ τ) :
    |max (min 1 ((qv:ℝ)-A (p.orderedModel.x j))) 0 - min 1 (p.orderedModel.family.tests.gap (profile r) j
      (p.orderedModel.family.tests.V r j))| ≤ 10*τ := by
  let b : ℝ := mark a m N n s j
  let v := p.orderedModel.family.tests.V r j
  let x := p.orderedModel.x j
  let z := row (p.orderedModel.k^2) (R d) x b
  let C := row (p.orderedModel.k^2) (R (p.orderedModel.d r)) x
  obtain ⟨hb,hv,hu⟩ := label_est h hm hn ht hj hrs
  have h2 : |z-C b| ≤ 2*τ := hd.cost _ _ _ hb
  have h3 : |C b-C v| ≤ 2*τ := (row_signal p.orderedModel.Kpos.le (Nat.cast_nonneg _)
    (by have := p.orderedModel.hs;positivity : 0 ≤ p.orderedModel.σ+1) hj.2 hb hv (trial_cont _ _) (trial_bound p.orderedModel.hs _)).trans hu
  have h4 := (ha.small _ hj.2).2.1
  have h5 := Uniform.penalty h1 h2 h3 h4
  have h6 : 0 ≤ min 1 (C v-p.orderedModel.family.leastRow (profile r) x) :=
    le_min zero_le_one (sub_nonneg.mpr ((p.orderedModel.signal_last r x).1 v))
  change |max (min 1 ((qv:ℝ)-A x)) 0 - min 1 (C v-p.orderedModel.family.leastRow (profile r) x)| ≤ _
  rw [← max_eq_left h6]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
    (by rw [sub_self,abs_zero];exact (abs_nonneg _).trans h5) h5)

theorem edits (p : Parameters) (m N n : ℕ) (s : Bits) (S : ℝ → ℝ) :
    patch a m N n s S =ᵐ[p.orderedModel.source] S := by
  have h : ∀ᵐ x ∂p.orderedModel.source, x ∉ range p.orderedModel.x := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using (countable_range p.orderedModel.x).measure_zero p.orderedModel.source
  filter_upwards [h] with x hx
  exact write_out _ _ _ (fun j _ he => hx ⟨j,he.symm⟩)

theorem patched (h : Matches a p) {m N n : ℕ} {τ : ℝ} {r s : Bits} {A S d : ℝ → ℝ}
    (hp : p.orderedModel.rationalStates) (ha : p.orderedModel.StateData m τ r d A S) (hd : Observation p.orderedModel.σ m N τ r d) :
    RationalStep (patch a m N n s S) ∧ Admissible p.orderedModel.source (patch a m N n s S) d ∧
    p.orderedModel.cost (patch a m N n s S) d = p.orderedModel.cost S d ∧
    (∀ x, |patch a m N n s S x| ≤ 2*|x|+(p.orderedModel.D+1/p.orderedModel.k+1)) ∧
    ∀ x : ℝ, |x| ≤ (m:ℝ)/8 → p.orderedModel.missed N x → p.orderedModel.gap r x (patch a m N n s S x) ≤ 9*τ := by
  have hf : RationalStep (patch a m N n s S) := write_table hp _ ha.finite.1 _
  have hk := p.orderedModel.hk
  have hs := p.orderedModel.hs
  have hD : 0 < p.orderedModel.D := p.orderedModel.family.hd
  have hu : ∀ x, |patch a m N n s S x| ≤ 2*|x|+(p.orderedModel.D+1/p.orderedModel.k+1) := by
    apply write_growth
    · intro x
      linarith [ha.growth x]
    intro j
    change |(mark a m N n s j:ℝ)| ≤ 2*|p.orderedModel.x j|+(p.orderedModel.D+1/p.orderedModel.k+1)
    linarith [label_bd h m N n s j,show 0 < 1/p.orderedModel.k by positivity]
  refine ⟨hf,?_,?_,hu,?_⟩
  · apply p.orderedModel.growth_admissible hf.meas hd.rational.meas
      (show 0 ≤ p.orderedModel.D+1/p.orderedModel.k+1+2*(p.orderedModel.σ+1) by positivity)
    · intro x; linarith [hu x]
    intro y; linarith [hd.growth y,show 0 < 1/p.orderedModel.k by positivity]
  · exact same_cost (same_of_ae hf.meas hd.rational.meas ha.finite.1.meas
      hd.rational.meas (edits (a := a) p m N n s S) Filter.EventuallyEq.rfl) _
  intro x hx he
  change p.orderedModel.gap r x (write p.orderedModel.x (mark a m N n s) S N x) ≤ 9*τ
  rw [write_out _ _ _ he]
  exact (ha.small _ hx).2.2

end Wits.Gaussian.Oracle

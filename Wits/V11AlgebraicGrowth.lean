/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11PolynomialBounds

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

def polynomialGrowth (f : ℂ → ℂ) :=
  ∃ (N : ℕ) (M R : ℝ), 0 < M ∧ 1 ≤ R ∧ ∀ z, R ≤ ‖z‖ → ‖f z‖ ≤ M * ‖z‖^N

theorem root_estimate {d : ℕ} (A : ℕ → ℂ) {u : ℂ} (hu : 1 ≤ ‖u‖)
    (he : (∑ i ∈ Finset.range (d+1), A i*u^i) = 0) :
    ‖u‖ * ‖A d‖ ≤ ∑ i ∈ Finset.range d, ‖A i‖ := by
  rw [Finset.sum_range_succ] at he
  have h1 := top_norm (d := d) A hu
  rw [eq_neg_of_add_eq_zero_left he,norm_neg,norm_mul,norm_pow,← mul_assoc] at h1
  exact le_of_mul_le_mul_right h1 (pow_pos (lt_of_lt_of_le zero_lt_one hu) _)

theorem algebraic_growth (P : BiPoly) (hp : P ≠ 0) {f : ℂ → ℂ}
    (he : ∀ z, substitute P f z = 0) : polynomialGrowth f := by
  let d := P.natDegree
  let I := Finset.range d
  let N := ∑ i ∈ I, (P.coeff i).natDegree
  let M := ∑ i ∈ I, massCoeff (P.coeff i)
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => mass_nn _
  have ht : P.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  obtain ⟨b,hb,R,_,hP⟩ := read_lower (P.coeff d) ht
  refine ⟨N,1+M/b,max 1 R,by positivity,le_max_left _ _,?_⟩
  intro z hz
  obtain ⟨h1,h2⟩ := max_le_iff.mp hz
  have h3 : 1 ≤ ‖z‖^N := one_le_pow₀ h1
  by_cases h : 1 ≤ ‖f z‖
  · have h4 : ‖f z‖ * b ≤ M * ‖z‖^N := by
      apply le_trans (mul_le_mul_of_nonneg_left (hP z h2) (norm_nonneg _))
      refine (root_estimate (d := d) (fun i => readPoly (P.coeff i) z) h (he z)).trans ?_
      unfold M I
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      exact read_upper _ (Finset.single_le_sum (f := fun j => (P.coeff j).natDegree)
        (fun _ _ => Nat.zero_le _) hi) h1
    have h5 := (le_div_iff₀ hb).mpr h4
    rw [add_mul,div_mul_eq_mul_div]
    linarith
  apply le_trans (le_of_not_ge h)
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) h3

theorem bounded_infinite {S : Set ℝ} (h : ¬S.Countable) :
    ∃ n : ℕ, (S ∩ Icc (-(n:ℝ)) n).Infinite := by
  by_contra! hn
  apply h
  refine (countable_iUnion (fun n : ℕ => (show (S ∩ Icc (-(n:ℝ)) n).Finite from hn n).countable)).mono ?_
  intro x hx
  obtain ⟨n,hx'⟩ := exists_nat_gt |x|
  exact mem_iUnion.mpr ⟨n,hx,abs_le.mp hx'.le⟩

theorem relation_identity (P : BiPoly) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hi : ∀ x : ℝ, f (T x) = (x:ℂ)) (ht : StrictMono T)
    (hm : 0 < p.source {x | evaluate P x (T x) = 0}) :
    ∀ z, substitute P f z = 0 := by
  let S := {x | evaluate P x (T x) = 0}
  have h : ¬S.Countable := fun hc => hm.ne' (hc.measure_zero p.source)
  obtain ⟨n,hn⟩ := bounded_infinite h
  let E := S ∩ Icc (-(n:ℝ)) n
  let C := Icc (T (-(n:ℝ))) (T n)
  have hC : IsCompact (Complex.ofReal '' C) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hs : Complex.ofReal '' (T '' E) ⊆ Complex.ofReal '' C := by
    apply Set.image_mono
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨ht.monotone hx.2.1,ht.monotone hx.2.2⟩
  have hE : (Complex.ofReal '' (T '' E)).Infinite :=
    (hn.image ht.injective.injOn).image Complex.ofReal_injective.injOn
  obtain ⟨z,_,hz⟩ := hE.exists_accPt_of_subset_isCompact hC hs
  have h0 : ∃ᶠ w in 𝓝[≠] z, substitute P f w = (fun _ => (0:ℂ)) w := by
    intro hh
    obtain ⟨v,⟨hv,t,⟨x,hx,rfl⟩,rfl⟩,hn'⟩ := (accPt_iff_frequently.mp hz |>.and_eventually
      (eventually_nhdsWithin_iff.mp hh)).exists
    apply hn' hv
    exact (substitute_real P (hi x)).trans (Complex.ofReal_eq_zero.mpr hx.1)
  have ha : AnalyticOnNhd ℂ (substitute P f) univ :=
    fun w _ => (substitute_entire P hf).analyticAt w
  exact fun w => ha.eqOn_of_preconnected_of_frequently_eq (fun _ _ => analyticAt_const)
    isPreconnected_univ (mem_univ z) h0 (mem_univ w)

end Wits.Gaussian.V11

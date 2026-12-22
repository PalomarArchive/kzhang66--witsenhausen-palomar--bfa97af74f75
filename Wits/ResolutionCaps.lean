/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionTangent

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

variable {a b m r : ℝ}
def cap (r m x : ℝ) := max 0 (r^2-(x-m)^2)
theorem cap_area (hr : 0 ≤ r) (m : ℝ) :
    Integrable (cap r m) ∧ (∫ x, cap r m x) = 4/3*r^3 := by
  let f := fun x => r^2-(x-m)^2
  have hf : Continuous f := by unfold f;fun_prop
  have he : cap r m = (Ioc (m-r) (m+r)).indicator f := by
    funext x
    by_cases hx : x ∈ Ioc (m-r) (m+r)
    · rw [indicator_of_mem hx,cap,max_eq_right]
      exact sub_nonneg.mpr (sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2]))
    rw [indicator_of_notMem hx,cap,max_eq_left]
    simp only [mem_Ioc,not_and,not_le] at hx
    rcases le_or_gt x (m-r) with h|h
    · nlinarith
    nlinarith [hx h]
  rw [he,integral_indicator measurableSet_Ioc]
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr
    (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self),?_⟩
  let F := fun x => r^2*x-(x-m)^3/3
  have hD (x) : HasDerivAt F (f x) x := by
    have h := hasDerivAt_id' x
    convert ((h.const_mul (r^2)).sub (((h.sub_const m).pow 3).div_const 3)) using 1
    unfold f;ring
  rw [← intervalIntegral.integral_of_le (by linarith : m-r ≤ m+r),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x) (hf.intervalIntegrable _ _)]
  unfold F;ring

theorem cap_total (hr : 0 ≤ r) (A : Finset ℝ) (m : ℝ → ℝ) :
    Integrable (fun x => ∑ v ∈ A, cap r (m v) x) ∧
    (∫ x, ∑ v ∈ A, cap r (m v) x) = A.card*(4/3*r^3) := by
  have hi (v : ℝ) (_ : v ∈ A) := (cap_area hr (m v)).1
  refine ⟨integrable_finsetSum A hi,?_⟩
  rw [integral_finsetSum A hi]
  simp only [(cap_area hr _).2,Finset.sum_const,nsmul_eq_mul]

theorem cap_floor {L S : ℝ → ℝ} {c : ℝ} {N : ℕ} (hab : a ≤ b) (hL : Integrable L)
    (hn : ∀ x, 0 ≤ L x) (hc : 0 ≤ c) (hN : 0 < N)
    (hS : levels N S) (m : ℝ → ℝ) (hh : ∀ x ∈ Icc a b, c*(x-m (S x))^2 ≤ L x) :
    c*(b-a)^3/(12*(N:ℝ)^2) ≤ ∫ x, L x := by
  obtain ⟨A,hcard,hA⟩ := hS
  let t := (b-a)/(2*N)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  obtain ⟨hi,he⟩ := cap_total ht A m
  let F := fun x => L x+c*(∑ v ∈ A, cap t (m v) x)
  have hf : Integrable F := hL.add (hi.const_mul _)
  have hn' (x) : 0 ≤ F x :=
    add_nonneg (hn x) (mul_nonneg hc (Finset.sum_nonneg fun _ _ => le_max_left _ _))
  have h1 : (∫ _ in Ioc a b, c*t^2) ≤ ∫ x, F x := by
    apply le_trans _ (setIntegral_le_integral (s := Ioc a b) hf (.of_forall hn'))
    apply setIntegral_mono_on (integrableOn_const (by simp)) hf.integrableOn measurableSet_Ioc
    intro x hx
    have h2 : t^2-(x-m (S x))^2 ≤ ∑ v ∈ A, cap t (m v) x := by
      apply le_trans (le_max_right (0:ℝ) _)
      exact Finset.single_le_sum (f := fun v => cap t (m v) x) (fun _ _ => le_max_left _ _) (hA x)
    unfold F
    linarith only [mul_le_mul_of_nonneg_left h2 hc,hh x (Ioc_subset_Icc_self hx)]
  unfold F at h1
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hab,smul_eq_mul,
    integral_add hL (hi.const_mul _),integral_const_mul,he] at h1
  have h2 : (A.card:ℝ) ≤ N := by exact_mod_cast hcard
  have heq : c*(b-a)^3/(12*(N:ℝ)^2) = (b-a)*(c*t^2) - c*(N*(4/3*t^3)) := by
    unfold t
    field_simp
    ring
  rw [heq]
  linarith only [h1,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2
    (by positivity : 0 ≤ 4/3*t^3)) hc]

end Wits.Gaussian.Resolution

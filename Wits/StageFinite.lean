/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageLayout

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Stage
open Parameters TableBound Transfer Wide
set_option maxHeartbeats 1050000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}
variable {c s l o α ρ β R₀ : ℝ}
open Real (exp log arctan)
variable {f g : ℝ → ℝ}
variable {δ : ℝ} {G : Set ℝ} {C : Finset ℝ}

theorem finite_centers (hl : Layout G f g α b δ) (M : ℝ) :
    ∃ C : Finset ℝ, ∀ u, u ∈ C ↔ u ∈ centers G f g δ ∧ |u| ≤ M := by
  classical
  let J := {u | u ∈ centers G f g δ ∧ |u| ≤ M}
  let F := fun u => ⌊u/δ⌋
  have him : F '' J ⊆ Icc (F (-M)) (F M) := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hu.2).1 hl.fine.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hu.2).2 hl.fine.le)⟩
  have hi : InjOn F J := by
    intro u hu v hv he
    by_contra hne
    have hu' : (F u:ℝ) ≤ u/δ := Int.floor_le _
    have hv' : (F v:ℝ) ≤ v/δ := Int.floor_le _
    have hu'' : u/δ < (F u:ℝ)+1 := Int.lt_floor_add_one _
    have hv'' : v/δ < (F v:ℝ)+1 := Int.lt_floor_add_one _
    rw [he] at hu' hu''
    have hh : |u/δ-v/δ| < 1 := abs_lt.mpr (by constructor <;>linarith)
    rw [← sub_div,abs_div,abs_of_pos hl.fine,div_lt_one hl.fine] at hh
    exact not_lt.mpr (apart_centers hl hu.1 hv.1 hne) hh
  have hf := ((finite_Icc _ _).subset him).of_finite_image hi
  exact ⟨hf.toFinset,fun u => hf.mem_toFinset⟩

def cap (b r v x : ℝ) := max (b^2/4-r-(x-v)^2) 0
theorem cap_nn (b r u x : ℝ) : 0 ≤ cap b r u x := le_max_right _ _
theorem cap_bound (hb : 0 < b) (hu : 0 ≤ u) (hc : 0 < cap b u v x) :
    |x-v| < b/2 := by
  have he : 0 < b^2/4-u-(x-v)^2 := (lt_max_iff.mp hc).resolve_right (lt_irrefl _)
  nlinarith [sq_abs (x-v)]
theorem cap_area (hu : u < b^2/4) (v : ℝ) :
    Integrable (cap b u v) ∧
    (∫ x, cap b u v x) = (2*√(b^2/4-u))^3/6 := by
  let r := √(b^2/4-u)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  have he : r^2 = b^2/4-u := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  let F := fun x => r^2-(x-v)^2
  have hi : IntegrableOn F (Ioc (v-r) (v+r)) :=
    (show Continuous F by unfold F;fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h : cap b u v = (Ioc (v-r) (v+r)).indicator F := by
    ext x
    rw [cap,← he]
    by_cases hx : x ∈ Ioc (v-r) (v+r)
    · rw [indicator_of_mem hx]
      exact max_eq_left (by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2)])
    rw [indicator_of_notMem hx]
    apply max_eq_right
    simp only [mem_Ioc,not_and,not_le] at hx
    rcases le_or_gt x (v-r) with h1|h1
    · nlinarith
    nlinarith [hx h1]
  rw [h]
  refine ⟨hi.integrable_indicator measurableSet_Ioc,?_⟩
  have h0 : v-r ≤ v+r := by linarith
  have he' := ramp (v-r) (v+r) (-v)
  rw [intervalIntegral.integral_of_le h0] at he'
  simp only [← sub_eq_add_neg] at he'
  rw [integral_indicator measurableSet_Ioc]
  unfold F
  rw [integral_sub ((integrableOn_const (ne_of_lt measure_Ioc_lt_top)))
    ((show Continuous (fun x => (x-v)^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    he',setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le h0]
  change _ = (2*r)^3/6
  ring

end Wits.Gaussian.Stage

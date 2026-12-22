/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageLayout

@[expose] public section
set_option backward.isDefEq.respectTransparency false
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
open Central

def outer (p : Parameters) (b y : ℝ) :=
  ((Iio 0).indicator (dens p)) (y+b) +
  ((Ici 0).indicator (dens p)) (y-b) +
  (Icc (-b) b).indicator (fun _ => p.maxDensity) y
theorem dens_nn (p : Parameters) (x : ℝ) : 0 ≤ dens p x := gaussianPDFReal_nonneg _ _ _
theorem outer_nn (p : Parameters) (b y : ℝ) : 0 ≤ outer p b y :=
  add_nonneg (add_nonneg (indicator_nonneg (fun x _ => dens_nn p x) _)
    (indicator_nonneg (fun x _ => dens_nn p x) _))
    (indicator_nonneg (fun _ _ => p.maxDensity_nn) _)
theorem outer_int (p : Parameters) (hb : 0 < b) :
    Integrable (outer p b) ∧ (∫ y, outer p b y) = 1 + 2*b*p.maxDensity := by
  have hh : Integrable (dens p) := integrable_gaussianPDFReal _ _
  have h1 := (hh.indicator (measurableSet_Iio (a := 0))).comp_add_right b
  have h2 := (hh.indicator (measurableSet_Ici (a := 0))).comp_sub_right b
  have h3 : Integrable ((Icc (-b) b).indicator (fun _ => p.maxDensity)) volume :=
    ((integrableOn_const (ne_of_lt measure_Icc_lt_top))).integrable_indicator measurableSet_Icc
  refine ⟨(h1.add h2).add h3,?_⟩
  unfold outer
  have he := integral_add_compl (s := Iio 0) measurableSet_Iio hh
  rw [compl_Iio] at he
  have h12 : Integrable (fun y => (Iio 0).indicator (dens p) (y+b) +
      (Ici 0).indicator (dens p) (y-b)) := h1.add h2
  rw [integral_add h12 h3,integral_add h1 h2,integral_add_right_eq_self,
    integral_sub_right_eq_self,integral_indicator measurableSet_Iio,
    integral_indicator measurableSet_Ici,he,integral_indicator measurableSet_Icc,setIntegral_const,
    smul_eq_mul,Real.volume_real_Icc_of_le (by linarith)]
  rw [show (∫ x, dens p x) = 1 from integral_gaussianPDFReal_eq_one 0 p.Vpos]
  ring

theorem dens_down (p : Parameters) (he : |y| ≤ |x|) : dens p x ≤ dens p y := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,sq_abs] at hh
  simp only [dens,gaussianPDFReal,NNReal.coe_mk,sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg hh) (by positivity))) (by positivity)
theorem dens_le (p : Parameters) (x : ℝ) : dens p x ≤ p.maxDensity := by
  apply le_trans (dens_down (y := 0) p (by simp))
  have := p.hs
  have hv : ((⟨p.σ^2,sq_nonneg _⟩ : NNReal) : ℝ) = p.σ^2 := rfl
  simp only [dens,gaussianPDFReal,maxDensity,sub_zero]
  try erw [NNReal.coe_mk]
  simp
theorem outer_le (p : Parameters) (he : |y| ≤ |x|+b) :
    dens p x ≤ outer p b y := by
  have h1 (z : ℝ) : 0 ≤ (Iio 0).indicator (dens p) z := indicator_nonneg (fun _ _ => dens_nn _ _) _
  have h2 (z : ℝ) : 0 ≤ (Ici 0).indicator (dens p) z := indicator_nonneg (fun _ _ => dens_nn _ _) _
  have h3 : 0 ≤ (Icc (-b) b).indicator (fun _ => p.maxDensity) y :=
    indicator_nonneg (fun _ _ => p.maxDensity_nn) _
  unfold outer
  rcases lt_or_ge y (-b) with h|h
  · apply le_add_of_le_of_nonneg _ h3
    apply le_add_of_le_of_nonneg _ (h2 _)
    rw [indicator_of_mem (show y+b ∈ Iio 0 from (by linarith : y+b < 0))]
    apply dens_down
    rw [abs_of_neg (by linarith : y+b<0)]
    linarith [(abs_le.mp he).1]
  rcases le_or_gt y b with h'|h'
  · rw [indicator_of_mem (show y ∈ Icc (-b) b from ⟨h,h'⟩)]
    exact le_add_of_nonneg_of_le (add_nonneg (h1 _) (h2 _)) (dens_le _ _)
  apply le_add_of_le_of_nonneg _ h3
  apply le_add_of_nonneg_of_le (h1 _) _
  rw [indicator_of_mem (show y-b ∈ Ici 0 from sub_nonneg.mpr h'.le)]
  apply dens_down
  rw [abs_of_pos (sub_pos.mpr h')]
  linarith [(abs_le.mp he).2]

end Wits.Gaussian.Stage

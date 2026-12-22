/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageEnvelope
public import Wits.StageFinite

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
open Central

def roofAt (p : Parameters) (b v : ℝ) := dens p (max (|v|-b/2) 0)

theorem cap_int (p : Parameters) (b v : ℝ) (hu : 0 ≤ u) :
    Integrable (cap b u v) p.source := by
  have hc : Continuous (cap b u v) := by unfold cap;fun_prop
  apply (integrable_const (b^2/4)).mono' hc.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (cap_nn _ _ _ _)]
  exact max_le (by nlinarith [sq_nonneg (x-v)]) (by positivity)

theorem cap_upper (p : Parameters) (hb : 0 < b) (hu : 0 ≤ u) (hu' : u < b^2/4) (v : ℝ) :
    (∫ x, cap b u v x ∂p.source) ≤ roofAt p b v * ((2*√(b^2/4-u))^3/6) := by
  obtain ⟨hi,he⟩ := cap_area hu' v
  obtain ⟨hj,hf⟩ := Gain.to_density (cap_int p b v hu)
  rw [← hf,← he,← integral_const_mul]
  apply integral_mono hj (hi.const_mul _)
  intro x
  change dens p x * cap b u v x ≤ roofAt p b v * cap b u v x
  rcases (cap_nn b u v x).eq_or_lt with hz|hz
  · rw [← hz,mul_zero,mul_zero]
  have hh := cap_bound hb hu hz
  apply mul_le_mul_of_nonneg_right _ hz.le
  apply dens_down
  rw [abs_of_nonneg (le_max_right _ (0:ℝ))]
  have hv := abs_sub_le v x 0
  rw [sub_zero,sub_zero,abs_sub_comm v x] at hv
  exact max_le (by linarith) (abs_nonneg _)

theorem cap_in_cell (p : Parameters) (hl : Layout G f g α b δ) (hv : v ∈ G) :
    (∫ x, cap b (f v+g v) v x ∂p.source) ≤ b^2/6 *
      ∫ y in cell f g α b v, outer p b y := by
  obtain ⟨hu,hv',hr⟩ := hl.basic _ hv
  obtain ⟨h1,h1'⟩ := side_bounds hl.small hl.tiny hl.pos hu
  obtain ⟨h2,h2'⟩ := side_bounds hl.small hl.tiny hl.pos hv'
  have hx := short_cell hl.small hl.tiny hl.pos
    (by positivity : 0 ≤ 2*√(b^2/4-(f v+g v))) hu hv' (by
      rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hr.le)];ring)
  have he : (∫ _ in cell f g α b v, roofAt p b v) ≤ ∫ y in cell f g α b v, outer p b y := by
    apply setIntegral_mono_on ((integrableOn_const (ne_of_lt measure_Ioc_lt_top)))
      (outer_int p hl.pos).1.integrableOn measurableSet_Ioc
    intro y hy
    apply outer_le
    rw [abs_of_nonneg (le_max_right _ (0:ℝ))]
    have ha : |y-v| ≤ b/2 := abs_le.mpr (by constructor <;> linarith [hy.1,hy.2])
    have hz := abs_sub_le y v 0
    rw [sub_zero,sub_zero] at hz
    linarith [le_max_left (|v|-b/2) (0:ℝ)]
  rw [setIntegral_const,smul_eq_mul,cell,Real.volume_real_Ioc_of_le (by linarith)] at he
  apply (cap_upper p hl.pos (add_nonneg hu hv') hr v).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ b^2/6))
  exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx
    (by norm_num : (0:ℝ) ≤ 6)) (show 0 ≤ roofAt p b v from dens_nn p _))
    (le_of_eq (by ring))

end Wits.Gaussian.Stage

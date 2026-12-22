/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveMesh
public import Wits.ObserveFourth
public import Wits.TailConstant

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : ℝ}

def away (r x : ℝ) := if r < |x| then size x else 0
theorem away_nn (r x : ℝ) : 0 ≤ away r x := by unfold away size;split <;> positivity
theorem away_le (r x : ℝ) : away r x ≤ size x := by
  unfold away size;split <;> first | exact le_rfl | positivity
theorem away_meas (r : ℝ) : Measurable (away r) :=
  Measurable.ite (measurableSet_lt measurable_const (continuous_id.abs.measurable))
    (by unfold size;fun_prop) measurable_const
omit [IsProbabilityMeasure μ] in
theorem away_int [IsFiniteMeasure μ] (h : Integrable (fun x => x^2) μ) (r : ℝ) :
    Integrable (away r) μ := by
  apply ((integrable_const 1).add h).mono' (away_meas r).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (away_nn r x)]
  exact away_le r x
theorem away_split {r m : ℝ} (hr : 2*r ≤ m) (u z : ℝ) :
    away m (u+z) ≤ 4*(away r u + away r z) := by
  by_cases hh : m < |u+z|
  · rw [away,if_pos hh]
    have he : (u+z)^2 ≤ 2*(u^2+z^2) := by linarith [sq_nonneg (u-z)]
    rcases le_total |u| |z| with h|h
    · have hz : r < |z| := by linarith [abs_add_le u z]
      have ht : away r z = 1+z^2 := if_pos hz
      unfold size
      linarith [sq_le_sq.mpr h,away_nn r u]
    have hu : r < |u| := by linarith [abs_add_le u z]
    have ht : away r u = 1+u^2 := if_pos hu
    unfold size
    linarith [sq_le_sq.mpr h,away_nn r z]
  rw [away,if_neg hh]
  exact mul_nonneg (by norm_num) (add_nonneg (away_nn _ _) (away_nn _ _))

theorem away_obs (h : prior μ B) {m r : ℝ} (hr : 2*r ≤ m) :
    Integrable (fun y => away m y*density μ y) ∧
    (∫ y, away m y*density μ y) ≤ 4*((∫ u, away r u ∂μ)+(∫ z, away r z ∂noise)) := by
  have hx := away_int h.1 r
  have hz := away_int (show Integrable (fun z : ℝ => z^2) noise from unit_second.1) r
  have hu : Integrable (fun w : ℝ × ℝ => away r w.1) (μ.prod noise) := by
    simpa using hx.mul_prod (integrable_const (μ := noise) (1:ℝ))
  have hv : Integrable (fun w : ℝ × ℝ => away r w.2) (μ.prod noise) := by
    simpa using (integrable_const (μ := μ) (1:ℝ)).mul_prod hz
  have hi : Integrable (fun y => away m y*density μ y) := by
    apply (mass_int h).1.mono' ((away_meas m).fun_mul (dct μ).measurable).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (away_nn _ _) (density_pos μ y).le)]
    exact mul_le_mul_of_nonneg_right (away_le _ _) (density_pos μ y).le
  have ha := (obs_iff (μ := μ) measurable_id (away_meas m) (away_nn m)).mpr hi
  refine ⟨hi,?_⟩
  change (∫ y, away m y*den μ id y) ≤ _
  rw [←obs_eq measurable_id (away_meas m) ha]
  apply le_trans (integral_mono ha ((hu.fun_add hv).const_mul 4) (fun w => away_split hr w.1 w.2))
  simp only [Pi.add_apply,integral_const_mul,integral_add hu hv,integral_fun_fst (away r),
    integral_fun_snd (away r),probReal_univ,one_smul]
  exact le_rfl

theorem away_gauss {v : ℝ≥0} (hv : v ≠ 0) {m i : ℕ} {r : ℝ}
    (hi : (i:ℝ)*(256*(v:ℝ)) ≤ (m:ℝ)^2) (hr : (m:ℝ)/8 ≤ r) :
    (∫ z, away r z ∂gaussianReal 0 v) ≤ 2*(4*(v:ℝ)+1)*(1/2:ℝ)^i := by
  have hu := Quad.effective_tail hv hi zero_le_one zero_lt_one (away r) (away_nn r)
    (fun z hz => if_neg (not_lt.mpr (hz.trans hr))) (fun z => by
      simpa [size,add_comm] using away_le r z)
  simpa using hu

end Wits.Gaussian.Observe

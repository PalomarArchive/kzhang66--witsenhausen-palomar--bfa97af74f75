/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WidePeaks
public import Wits.WideMajorant

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 150000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}

theorem peak_bounds (hf : Test F B) (ht : |t| ≤ 1) (q : ℝ × ℝ) :
    0 ≤ peak F t q ∧ peak F t q ≤ rectangle B q := by
  obtain ⟨u,hu,he,_⟩ := peak_max hf t q
  have h (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : |t*x| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ ht (abs_nonneg _) (abs_le.mpr hx)
  rw [he]
  unfold slide rectangle
  dsimp only
  refine ⟨mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hf.nn _),?_⟩
  apply mul_le_mul (env_bound (by rw [add_sub_cancel_left];exact h _ hu.1))
    _ (hf.nn _) (env_pos _).le
  by_cases hy : q.2 ∈ Icc (-3:ℝ) 3
  · rw [indicator_of_mem hy]
    exact hf.le _
  rw [indicator_of_notMem hy,hf.off]
  dsimp only
  by_contra! h'
  have hv := abs_sub (q.2+t*u.2) (t*u.2)
  rw [add_sub_cancel_right] at hv
  exact hy (abs_le.mp (by linarith [h _ hu.2] : |q.2| ≤ 3))

theorem peak_meas (hf : Test F B) (t : ℝ) : Measurable (peak F t) := by
  have h : Continuous (fun q : ℝ × ℝ => (t,q)) := continuous_const.prodMk continuous_id
  have he := (peak_cont hf).comp h
  simp only [Function.comp_def,Function.uncurry_apply_pair] at he
  exact he.measurable

theorem peak_int (hf : Test F B) (ht : |t| ≤ 1) : Integrable (peak F t) plane := by
  apply (rectangle_int B).mono' (peak_meas hf t).aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_eq_abs,abs_of_nonneg (peak_bounds hf ht q).1]
  exact (peak_bounds hf ht q).2

def area (F : ℝ × ℝ → ℝ) (t : ℝ) := ∫ q, peak F t q ∂plane
theorem area_limit (hf : Test F B) {r : ℕ → ℝ} (hb : ∀ n, |r n| ≤ 1) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => area F (r n)) atTop (𝓝 (area F 0)) := by
  apply tendsto_integral_of_dominated_convergence (rectangle B)
    (fun n => (peak_meas hf (r n)).aestronglyMeasurable) (rectangle_int B)
  · intro n
    filter_upwards with q
    rw [Real.norm_eq_abs,abs_of_nonneg (peak_bounds hf (hb n) q).1]
    exact (peak_bounds hf (hb n) q).2
  filter_upwards with q
  have h : Tendsto (fun n => (r n,q)) atTop (𝓝 (0,q)) := hr.prodMk_nhds tendsto_const_nhds
  have he := ((peak_cont hf).tendsto (0,q)).comp h
  simpa only [Function.comp_def,Function.uncurry_apply_pair] using he
end Wits.Gaussian.Wide


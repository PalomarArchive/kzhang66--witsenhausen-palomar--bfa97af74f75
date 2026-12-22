/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteCentered
public import Wits.ResolutionScale

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

theorem scale_point (w : ℝ) (ha : 0 < a) (x : ℝ) :
    (lattice (a*w) (1/2) (a*x)-a*x)^2 = a^2*(lattice w (1/2) x-x)^2 := by
  unfold lattice
  rw [mul_div_mul_left _ _ ha.ne']
  ring

theorem scale_bound (p : Parameters) (hw : 0 < w) (ha : 1 ≤ a) :
    M p (a*w) ≤ a^3*M p w := by
  have hp := p.hs
  have h0 : 0 < a := by linarith
  let F (d z : ℝ) := (lattice d (1/2) (p.σ*z)-p.σ*z)^2
  have hh (d : ℝ) (hd : 0 < d) : Integrable (fun x => F d x*bell x) ∧
      (∫ x, F d x*bell x) = M p d := by
    have hi : Integrable (fun x => (lattice d (1/2) x-x)^2) p.source := effort_int hd _
    have hm : Measurable (fun z : ℝ => p.σ*z) := measurable_const.mul measurable_id
    rw [← rescaled p] at hi
    refine ⟨(Resolution.unit_pdf _).1.mp (hi.comp_measurable hm),?_⟩
    unfold M
    simp_rw [nearest hd,sq_abs]
    rw [← (Resolution.unit_pdf _).2,← rescaled p,integral_map hm.aemeasurable hi.aestronglyMeasurable]
  obtain ⟨hi,he⟩ := hh w hw
  obtain ⟨hj,hf⟩ := hh (a*w) (by positivity)
  have hz : (∫ x, F (a*w) (a*x)*bell (a*x)) ≤ ∫ x, a^2*(F w x*bell x) := by
    apply integral_mono ((integrable_comp_mul_left_iff
      (fun t => F (a*w) t*bell t) h0.ne').mpr hj) (hi.const_mul _)
    intro x
    have ht : bell (a*x) ≤ bell x := by
      rw [bell_eq,bell_eq,Quad.shape,Quad.shape]
      apply mul_le_mul_of_nonneg_left _ norm_pos.le
      rw [Real.exp_le_exp,mul_pow]
      linarith only [le_mul_of_one_le_left (sq_nonneg x) (one_le_pow₀ (n := 2) ha)]
    change F (a*w) (a*x)*bell (a*x) ≤ a^2*(F w x*bell x)
    have hq : F (a*w) (a*x) = a^2*F w x := by
      unfold F
      rw [mul_left_comm p.σ a]
      exact scale_point w h0 _
    rw [hq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by unfold F;positivity)
  rw [Measure.integral_comp_mul_left (fun t => F (a*w) t*bell t) a,smul_eq_mul,
    abs_of_pos (inv_pos.mpr h0),hf,integral_const_mul,he] at hz
  exact ((inv_mul_le_iff₀ h0).mp hz).trans_eq (by ring)
end Wits.Gaussian.V13.Fin

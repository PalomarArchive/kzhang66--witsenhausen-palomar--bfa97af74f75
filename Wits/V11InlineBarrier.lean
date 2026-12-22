/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.TraceRisk
public import Wits.V11InlineStage

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Inline
open Gaussian.Trace
variable {f s w : ℝ}

theorem trace_large (ha : 0 < a) (hf : 1 ≤ a*f) :
    barrier f a = f ∧
    ∀ e : ℝ, 0 ≤ e → (e+f)*Real.exp (-(a*e)-e^2/2) ≤ f := by
  have hp : 0 < f := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hf) ha.le
  have he : barrier f a = f := by
    rw [barrier,max_eq_right (sub_nonpos.mpr hf)]
    simp [hp.le]
  refine ⟨he,fun e he' => ?_⟩
  simpa only [he] using barrier_trial ha hp.le he' (he.symm ▸ hp)

theorem trace_supremum (ha : 0 < a) (w e : ℝ) :
    (e+w)*Real.exp (-(a*e)-e^2/2) ≤ Real.exp (a*w-1)/a := by
  have hh : a*(e+w) ≤ Real.exp (a*(e+w)-1) := by
    linarith only [Real.add_one_le_exp (a*(e+w)-1)]
  rw [le_div_iff₀ ha]
  calc
    _ = a*(e+w)*Real.exp (-(a*e)-e^2/2) := by ring
    _ ≤ Real.exp (a*(e+w)-1)*Real.exp (-(a*e)) :=
      mul_le_mul hh (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add];congr 1;ring

theorem trace_exponential_bound (ht : x ≤ 0) : Real.exp x ≤ 1+x+x^2/2 := by
  let f (z : ℝ) := Real.exp z - z - z^2/2
  have h (z : ℝ) : HasDerivAt f (Real.exp z-1-z) z := by
    convert (((Real.hasDerivAt_exp z).sub (hasDerivAt_id' z)).sub
      (((hasDerivAt_id' z).pow 2).div_const 2)) using 1
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg (fun z => (h z).differentiableAt) fun z => by
    rw [(h z).deriv];linarith only [Real.add_one_le_exp z]
  have h1 := hm ht
  unfold f at h1
  rw [Real.exp_zero] at h1
  linarith

theorem exponential_slope (hx : 0 ≤ x) : (0.367:ℝ) ≤ Real.exp (x-1) := by
  apply le_trans _ (Real.exp_le_exp.mpr (show -1 ≤ x-1 by linarith))
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
  linarith only [Real.exp_one_lt_d9]

theorem trace_taylor (ha : 0 < a) (hf : a*f ≤ 1) (hw : 0 ≤ w) (hle : w ≤ f) :
    Real.exp (a*w-1)/a ≤ f+(1-a*f)^2/(2*a)-0.367*(f-w) := by
  have hlo := mul_nonneg ha.le hw
  have hh := mul_le_mul_of_nonneg_left hle ha.le
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a*f-a*w)) (Real.exp_pos (a*w-1)).le
  rw [←Real.exp_add,show a*f-a*w+(a*w-1)=a*f-1 by ring] at he
  have h1 := mul_le_mul_of_nonneg_left (exponential_slope hlo) (sub_nonneg.mpr hh)
  have h2 := trace_exponential_bound (sub_nonpos.mpr hf)
  rw [div_le_iff₀ ha]
  have h3 : (1-a*f)^2/(2*a) * a = (1-a*f)^2/2 := by field_simp
  rw [sub_mul,add_mul,h3]
  linarith only [he,h1,h2]

theorem trace_at_barrier (ha : 0 < a) (hf : a*f < 1) (hw : 0 < barrier f a) :
    Real.exp (a*barrier f a-1)/a ≤ f := by
  have h : barrier f a = f-(1-a*f)^2/(0.734*a) := by
    rw [barrier,max_eq_left (sub_nonneg.mpr hf.le)] at hw ⊢
    exact max_eq_left (lt_of_not_ge fun hn => by rw [max_eq_right hn] at hw; exact (lt_irrefl _ hw)).le
  have ht : barrier f a ≤ f := by rw [h];exact sub_le_self _ (by positivity)
  refine (trace_taylor ha hf.le hw.le ht).trans ?_
  rw [h]
  apply le_of_eq
  field_simp
  ring
end Inline

end Wits.Gaussian.V11

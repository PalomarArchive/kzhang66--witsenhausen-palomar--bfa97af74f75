/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.AnalyticCutoff

@[expose] public section
/- Last two tests of Eq. (C.1). Keep half of the Gaussian exponent
   as an integrable envelope, and use the other half at the threshold. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Cutoff
set_option maxHeartbeats 1000000

theorem half_kernel {d : ℝ} (hd : 0 < d) (A B : ℝ) :
    Integrable (fun z : ℝ => (A*z^2+B)*Real.exp (-d*z^2)) := by
  have h (n : ℕ) : Integrable (fun z : ℝ => z^n * Real.exp (-d*z^2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hd
      (show (-1:ℝ) < (n:ℝ) from lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  apply (((h 2).const_mul A).add ((h 0).const_mul B)).congr
  filter_upwards with z
  simp only [Pi.add_apply]
  ring

theorem gaussian_decay {v : ℝ≥0} (hv : v ≠ 0) {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (F : ℕ → ℝ → ℝ)
    (hf : ∀ m z, 0 ≤ F m z)
    (hsmall : ∀ (m : ℕ) (z : ℝ), |z| ≤ (m:ℝ)/8 → F m z = 0)
    (hlarge : ∀ m z, F m z ≤ A*z^2+B) :
    Decay (fun m => ∫ z, F m z ∂gaussianReal 0 v) := by
  have hv' : (0:ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  let d : ℝ := 1/(4*(v:ℝ))
  have hd : 0 < d := by unfold d; positivity
  let C := (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹
  have hc : 0 ≤ C := by unfold C; positivity
  let g := fun z : ℝ => C*((A*z^2+B)*Real.exp (-d*z^2))
  have hg : Integrable g := (half_kernel hd A B).const_mul C
  apply slow_decay (show 0 < d/64 by positivity) (Slow.constant (∫ z, g z))
  refine .of_forall fun m => ?_
  rw [integral_gaussianReal_eq_integral_smul hv,← integral_mul_const]
  refine integral_mono_of_nonneg ?_ (hg.mul_const _) ?_
  · filter_upwards with z
    rw [smul_eq_mul]
    exact mul_nonneg (gaussianPDFReal_nonneg ..) (hf m z)
  filter_upwards with z
  rw [smul_eq_mul,gaussianPDFReal,sub_zero]
  change C * Real.exp (-z^2/(2*(v:ℝ))) * F m z ≤
    C*((A*z^2+B)*Real.exp (-d*z^2)) * Real.exp (-(d/64)*(m:ℝ)^2)
  by_cases hz : |z| ≤ (m:ℝ)/8
  · rw [hsmall _ _ hz,mul_zero];positivity
  have hz' := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (m:ℝ)/8) (not_le.mp hz).le 2
  rw [sq_abs] at hz'
  have hp : Real.exp (-z^2/(2*(v:ℝ))) ≤ Real.exp (-d*z^2)*Real.exp (-(d/64)*(m:ℝ)^2) := by
    rw [← Real.exp_add,Real.exp_le_exp,show -z^2/(2*(v:ℝ)) = -d*z^2-d*z^2 by unfold d;ring]
    linarith only [mul_le_mul_of_nonneg_left hz' hd.le]
  have hn := mul_le_mul_of_nonneg_left (mul_le_mul hp (hlarge m z) (hf m z) (by positivity)) hc
  linarith only [hn]

theorem source_decay (p : Parameters) : Decay (fun m => ∫ x, p.srcTail m x ∂p.source) := by
  apply gaussian_decay p.Vpos p.Kpos.le (sq_nonneg (3+2*(p.σ+1))) p.srcTail
  · intro m x
    by_cases h : (m:ℝ)/8 < |x|
    · rw [Parameters.srcTail,indicator_of_mem (show x ∈ {y : ℝ | (m:ℝ)/8 < |y|} from h)]
      positivity
    rw [Parameters.srcTail,indicator_of_notMem (show x ∉ {y : ℝ | (m:ℝ)/8 < |y|} from h)]
  · intro m x h
    exact indicator_of_notMem (show x ∉ {y : ℝ | (m:ℝ)/8 < |y|} from not_lt.mpr h) _
  intro m x
  by_cases h : (m:ℝ)/8 < |x|
  · rw [Parameters.srcTail,indicator_of_mem (show x ∈ {y : ℝ | (m:ℝ)/8 < |y|} from h)]
  rw [Parameters.srcTail,indicator_of_notMem (show x ∉ {y : ℝ | (m:ℝ)/8 < |y|} from h)]
  positivity

theorem noise_decay {s : ℝ} (hs : 0 ≤ s) :
    Decay (fun m : ℕ => ∫ z, tail m s z ∂noise) := by
  apply gaussian_decay one_ne_zero (by norm_num : (0:ℝ) ≤ 128)
    (by positivity : (0:ℝ) ≤ 2*(2*s+2)^2) (fun m z => tail m s z)
  · intro m z
    by_cases h : (m:ℝ)/2 < |z|
    · rw [tail,indicator_of_mem (show z ∈ {y : ℝ | (m:ℝ)/2 < |y|} from h)]
      exact sq_nonneg _
    rw [tail,indicator_of_notMem (show z ∉ {y : ℝ | (m:ℝ)/2 < |y|} from h)]
  · intro m z h
    exact indicator_of_notMem (show z ∉ {y : ℝ | (m:ℝ)/2 < |y|} from
      not_lt.mpr (show |z| ≤ (m:ℝ)/2 by linarith [abs_nonneg z])) _
  intro m z
  by_cases h : (m:ℝ)/2 < |z|
  · rw [tail,indicator_of_mem (show z ∈ {y : ℝ | (m:ℝ)/2 < |y|} from h)]
    apply (pow_le_pow_left₀ (by unfold W;positivity : 0 ≤ W m s z)
      (by unfold W;linarith : W m s z ≤ 8*|z|+(2*s+2)) 2).trans
    linarith only [sq_nonneg (8*|z|-(2*s+2)),sq_abs z]
  rw [tail,indicator_of_notMem (show z ∉ {y : ℝ | (m:ℝ)/2 < |y|} from h)]
  positivity
end Wits.Gaussian.Cutoff

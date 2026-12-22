/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11CoefficientBox

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

variable {d : ℕ} {C : Coefs d}

def unitBox (C : Coefs d) : Coefs d := ‖C‖⁻¹ • C

theorem unit_mem (hc : C ≠ 0) : unitBox C ∈ Metric.sphere (0 : Coefs d) 1 := by
  rw [Metric.mem_sphere,dist_zero_right,unitBox,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]

theorem unit_eval (C : Coefs d) (x y : ℝ) :
    boxEval (unitBox C) x y = ‖C‖⁻¹ * boxEval C x y := by
  simp only [boxEval,unitBox,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]

theorem zero_mass (ht : T ∈ p.canonical) (hb : band p) (hc : C ≠ 0) :
    p.source {x | boxEval C x (T x) = 0} = 0 := by
  have hm := no_relation ht hb (box_ne hc)
  simp_rw [eval_box (degree_box C),coeff_box] at hm
  exact hm

theorem box_tendsto {u : ℕ → Coefs d} {v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 C))
    (hv : Tendsto v atTop (𝓝 y)) (x : ℝ) :
    Tendsto (fun n => boxEval (u n) x (v n)) atTop (𝓝 (boxEval C x y)) := by
  unfold boxEval
  apply tendsto_finsetSum
  intro i _
  refine Tendsto.mul_const _ ?_
  apply tendsto_finsetSum
  intro j _
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hu i) j).mul (hv.pow _)

theorem box_meas (C : Coefs d) (ha : Measurable A) :
    MeasurableSet {x | boxEval C x (A x) = 0} := by
  apply measurableSet_eq_fun _ measurable_const
  unfold boxEval
  fun_prop

theorem box_vanish {u : ℕ → Coefs d} {V : ℕ → ℝ → ℝ}
    (ht : T ∈ p.canonical) (hb : band p) (hc : C ≠ 0) (hu : Tendsto u atTop (𝓝 C))
    (hm : ∀ n, Measurable (V n))
    (hx : ∀ᵐ x ∂p.source, Tendsto (fun n => V n x) atTop (𝓝 (T x))) :
    Tendsto (fun n => p.source.real {x | boxEval (u n) x (V n x) = 0}) atTop (𝓝 0) := by
  classical
  let E := fun n => {x | boxEval (u n) x (V n x) = 0}
  have he (n) : MeasurableSet (E n) := box_meas _ (hm n)
  have hae : ∀ᵐ x ∂p.source, boxEval C x (T x) ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq,not_not]
    exact zero_mass ht hb hc
  have hlim : Tendsto (fun n => ∫ x, (E n).indicator (1 : ℝ → ℝ) x ∂p.source)
      atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂p.source)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (measurable_const.indicator (he n)).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with x
      simp only [indicator]
      split <;> norm_num
    filter_upwards [hae,hx] with x hne hv
    apply tendsto_const_nhds.congr'
    filter_upwards [(box_tendsto hu hv x).eventually (isOpen_ne.mem_nhds hne)] with n hn
    exact (indicator_of_notMem (show x ∉ E n from hn) _).symm
  simp only [integral_indicator_one (he _),integral_zero] at hlim
  exact hlim

end Wits.Gaussian.V11

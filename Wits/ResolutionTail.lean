/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionSign
public import Wits.RemoteReflect

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open TableBound
variable {N : ℕ}
def tail (b x : ℝ) := (Ici b).indicator (fun t => t^2-b*t) x
def spill (b x : ℝ) := tail b x + tail b (-x)

theorem tail_formula (b : ℝ) :
    Integrable (tail b) noise ∧ (∫ x, tail b x ∂noise) = TableBound.Q b := by
  have hi : Integrable (fun x => x^2-b*x) noise :=
    (noise_int 2).sub (Remote.centered_noise.1.const_mul _)
  refine ⟨hi.indicator measurableSet_Ici,?_⟩
  unfold tail
  rw [integral_indicator measurableSet_Ici,integral_sub (noise_int 2).integrableOn
    (Remote.centered_noise.1.const_mul _).integrableOn,integral_const_mul,moment_tail]
  have h := tail_two b
  rw [integral_sub (noise_int 2).integrableOn (integrable_const _),setIntegral_const,
    smul_eq_mul,mul_one] at h
  unfold TableBound.Q;linarith

theorem spill_eq {b : ℝ} (hb : 0 < b) (x : ℝ) :
    spill b x = |x| *max 0 (|x|-b) := by
  unfold spill tail
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,indicator_of_notMem (show -x ∉ Ici b by simp;linarith)]
    rcases le_or_gt b x with ht|ht
    · rw [indicator_of_mem (show x ∈ Ici b from ht),max_eq_right (sub_nonneg.mpr ht)];ring
    rw [indicator_of_notMem (show x ∉ Ici b from not_le.mpr ht),max_eq_left
      (sub_nonpos.mpr ht.le),mul_zero,zero_add]
  rw [abs_of_nonpos h,indicator_of_notMem (show x ∉ Ici b from not_le.mpr (h.trans_lt hb))]
  rcases le_or_gt b (-x) with ht|ht
  · rw [indicator_of_mem (show -x ∈ Ici b from ht),max_eq_right (sub_nonneg.mpr ht)];ring
  rw [indicator_of_notMem (show -x ∉ Ici b from not_le.mpr ht),max_eq_left
    (sub_nonpos.mpr ht.le),mul_zero,zero_add]

theorem spill_bound (hN : 2 ≤ N) :
    Integrable (spill (edge N)) noise ∧ (∫ x, spill (edge N) x ∂noise) ≤ 1/(N*edge N) := by
  let b := edge N
  obtain ⟨ht,he⟩ := tail_formula b
  have hm : Measurable (tail b) := by unfold tail;exact Measurable.indicator (by fun_prop) measurableSet_Ici
  have hi : Integrable (fun x => tail b (-x)) noise := by
    have hx : noise.map (fun x => -x) = noise := Remote.reflect_map _
    exact (integrable_map_measure hm.aestronglyMeasurable measurable_neg.aemeasurable).mp (by rwa [hx])
  refine ⟨ht.add hi,?_⟩
  have hf : (∫ x, tail b (-x) ∂noise) = TableBound.Q b := (Remote.reflect_int 1 hm).trans he
  change (∫ x, tail b x + tail b (-x) ∂noise) ≤ 1/(N*b)
  rw [integral_add ht hi,hf,he,← div_div]
  have hb : 0 < b := (edge_rules hN).1
  apply (le_div_iff₀ hb).mpr
  have h1 : b*TableBound.Q b ≤ bell b := by
    rw [← moment_tail,TableBound.Q,mul_comm,← smul_eq_mul,← setIntegral_const]
    apply setIntegral_mono_on (integrable_const _) Remote.centered_noise.1.integrableOn measurableSet_Ici
    intro x hx
    exact hx
  have h2 : unitFactor ≤ 1/2 := by
    rw [unitFactor,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_three])
  have hh : bell b ≤ 1/2*(1/N) := by
    rw [bell_eq,Quad.shape,show Real.exp (-(b^2/2)) = 1/(N:ℝ) from (edge_rules hN).2.2]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  linarith only [h1,hh]

end Wits.Gaussian.Resolution

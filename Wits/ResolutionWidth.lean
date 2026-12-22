/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionCentroid

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open TableBound
variable {N i : ℕ} {x b : ℝ}

def edge (N : ℕ) := Real.sqrt (2*Real.log N)
theorem edge_rules (hN : 2 ≤ N) :
    0 < edge N ∧ Real.exp ((edge N)^2/2) = N ∧ Real.exp (-((edge N)^2/2)) = 1/(N:ℝ) := by
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N from hN)
  have hl := Real.log_pos hn
  have he : (edge N)^2/2 = Real.log N := by
    rw [edge,Real.sq_sqrt (by positivity)];ring
  rw [he,Real.exp_neg,Real.exp_log (by linarith),one_div]
  exact ⟨by unfold edge;positivity,rfl,rfl⟩

theorem mean_exp (hi : i < N) (t : ℝ) :
    Real.exp (t*avg N i)*(1/N) ≤ Real.exp (t^2/2) := by
  have he : (∫ x : ℝ, Real.exp (t*x) ∂noise) = Real.exp (t^2/2) := by
    simpa [mgf] using mgf_gaussianReal (p := noise) (X := id)
      (μ := 0) (v := 1) ⟨aemeasurable_id,by rw [Measure.map_id];rfl⟩ t
  have hi' : Integrable (fun x => Real.exp (t*x)) noise := by
    by_contra h
    exact (Real.exp_pos _).ne' (he.symm.trans (integral_undef h))
  have hm : (∫ x in cell N i, t*(x-avg N i)+1 ∂noise) = 1/N := by
    have h1 : Integrable (fun x => x-avg N i) noise := Remote.centered_noise.1.sub (integrable_const _)
    rw [integral_add (h1.const_mul _).integrableOn (integrable_const _),integral_const_mul,
      mean_cancel hi,setIntegral_const,smul_eq_mul,cell_mass hi];ring
  rw [←he,←hm,← integral_const_mul]
  apply le_trans _ (setIntegral_le_integral (s := cell N i) hi' (.of_forall fun x => (Real.exp_pos _).le))
  have hj : Integrable (fun x => t*(x-avg N i)+1) noise :=
    ((Remote.centered_noise.1.sub (integrable_const _)).const_mul t).add (integrable_const _)
  apply setIntegral_mono_on (hj.const_mul _).integrableOn hi'.integrableOn (cell_meas N i)
  intro x _
  apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*(x-avg N i))) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,show t*avg N i+t*(x-avg N i)=t*x by ring]

theorem avg_bound (hN : 2 ≤ N) (hi : i < N) : |avg N i| ≤ edge N := by
  obtain ⟨hp,he,_⟩ := edge_rules hN
  have hn : (0:ℝ) < N := by positivity
  have hh (t : ℝ) (ht : t^2 = (edge N)^2) : t*avg N i ≤ (edge N)^2 := by
    have h := mean_exp hi t
    rw [ht,mul_one_div,div_le_iff₀ hn,← he,← Real.exp_add,Real.exp_le_exp] at h
    linarith only [h]
  exact abs_le.mpr ⟨le_of_mul_le_mul_left (by linarith only [hh (-edge N) (neg_sq _)]) hp,
    le_of_mul_le_mul_left (by linarith only [hh (edge N) rfl]) hp⟩

end Wits.Gaussian.Resolution

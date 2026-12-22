/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideMeas
public import Wits.WideCell

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 3000000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}

def displacement (w : ℝ) (x t : ℝ) := (lattice w t x - x)^2
theorem bounded (hw : 0 < w) (x t : ℝ) : |displacement w x t| ≤ (w/2)^2 := by
  rw [displacement,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (half_width hw _ _) _

theorem avg (hw : 0 < w) (x : ℝ) :
    (∫ t in Ioc (0:ℝ) 1, displacement w x t) = w^2/12 := by
  simp_rw [displacement,residual hw,mul_pow]
  rw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,one_period]
  ring

theorem effort_int [IsProbabilityMeasure μ] (hw : 0 < w) (t : ℝ) :
    Integrable (fun x => (lattice w t x-x)^2) μ := by
  apply (integrable_const ((w/2)^2)).mono'
    (((grid_fixed w t).sub measurable_id).pow_const 2).aestronglyMeasurable
  exact .of_forall (fun x => (Real.norm_eq_abs _).le.trans (bounded hw x t))

theorem choose_offset (μ : Measure ℝ) [IsProbabilityMeasure μ] (hw : 0 < w) :
    ∃ t ∈ Ioc (0:ℝ) 1, (∫ x, (lattice w t x-x)^2 ∂μ) ≤ w^2/12 := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  haveI : IsProbabilityMeasure ν := ⟨by simp [ν,Real.volume_Ioc]⟩
  have hm : Measurable (Function.uncurry (displacement w)) :=
    ((grid_joint w).sub measurable_fst).pow_const 2
  have hi : Integrable (Function.uncurry (displacement w)) (μ.prod ν) := by
    apply (integrable_const ((w/2)^2)).mono' hm.aestronglyMeasurable
    exact .of_forall (fun q => (Real.norm_eq_abs _).le.trans (bounded hw q.1 q.2))
  let F := fun t => ∫ x, displacement w x t ∂μ
  have he : (∫ t, F t ∂ν) = w^2/12 := by
    unfold F
    rw [← integral_integral_swap hi]
    have h : ∀ x, (∫ t, displacement w x t ∂ν) = w^2/12 := avg hw
    simp_rw [h]
    simp
  have hf : Integrable F ν := hi.integral_prod_right
  by_contra! h
  have ha : ∀ᵐ t ∂ν, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hn : 0 ≤ᵐ[ν] (fun t => F t-w^2/12) := ha.mono (fun t ht => sub_nonneg.mpr (h t ht).le)
  have hz : (fun t => F t-w^2/12) =ᵐ[ν] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hn (hf.sub (integrable_const _))).mp
    rw [integral_sub hf (integrable_const _),he,integral_const,probReal_univ,one_smul,sub_self]
  obtain ⟨t,ht,hz⟩ := (ha.and hz).exists
  exact (h t ht).ne (sub_eq_zero.mp hz).symm
end Wits.Gaussian.Wide

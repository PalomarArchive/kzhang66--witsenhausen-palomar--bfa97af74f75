/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseSlice

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Inverse
open Central Refit Knots
variable {u v d w f₀ q r : ℝ} {f : ℝ → ℝ}

def domain (p : Parameters) (A : ℝ → ℝ) (a b : ℝ) :=
  Icc (coord p A a) (coord p A b)
def flow (p : Parameters) (A B : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) :=
  f z.1*flux p B (target p A a b) z
theorem rectangle (h : Response p A B) (a b : ℝ) (hf : Continuous f) :
    Integrable (flow p A B a b f)
      ((volume.restrict (domain p A a b)).prod (volume.restrict (Icc a b))) := by
  rw [Measure.prod_restrict]
  let g (z : ℝ × ℝ) := f z.1*(state p B z.2-z.1)
  have hg : Continuous g :=
    (hf.comp continuous_fst).fun_mul ((h.state_cont.comp continuous_snd).fun_sub continuous_fst)
  have hi : IntegrableOn (fun z => |g z|) ((domain p A a b) ×ˢ Icc a b)
      (volume.prod volume) :=
    hg.abs.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hu : Measurable (target p A a b) := by unfold target secant;fun_prop
  have hm := h.output.1
  have hd : Measurable (fun z : ℝ × ℝ => diffInd (B z.1) (target p A a b z.1) z.2) :=
    (measurable_const.ite (measurableSet_le (hm.comp measurable_fst) measurable_snd)
      measurable_const).fun_sub
    (measurable_const.ite (measurableSet_le (hu.comp measurable_fst) measurable_snd)
      measurable_const)
  have he : flow p A B a b f =
      fun z => g z * diffInd (B z.1) (target p A a b z.1) z.2 := by
    funext z;unfold flow flux g;ring
  rw [he]
  apply hi.mono' (hg.measurable.fun_mul hd).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  unfold diffInd
  split_ifs <;> norm_num
end Inverse

end Wits.Gaussian.V13

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CentralMean
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
/- A one-dimensional crossing estimate with continuous weights, using
   divided differences at a maximum. No regularity of S beyond its
   Lipschitz bound and no monotonicity are used. -/
variable {S A B w : ℝ → ℝ} {M l r : ℝ}

theorem compare (hs : Continuous S)
    (hl : ∀ x y, |S x-S y| ≤ M*|x-y|) (ha : Differentiable ℝ A) (hb : Differentiable ℝ B)
    (hd : ∀ x, |deriv A (S x)| *M < deriv B x) (hr : l < r) :
    A (S r)-B r ≤ A (S l)-B l := by
  by_contra! h
  let F := fun t => A (S t)-B t
  have hf : Continuous F := (ha.continuous.comp hs).sub hb.continuous
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.le) hf.continuousOn
  have hx' : l < x := hx.1.lt_of_ne (by
    intro e
    have hh : F r ≤ F x := hm (right_mem_Icc.mpr hr.le)
    rw [← e] at hh
    exact (not_le.mpr h) hh)
  have ht : Tendsto (fun y => |dslope A (S x) (S y)| *M) (𝓝[<] x) (𝓝 (|deriv A (S x)| *M)) := by
    have hh := (continuousAt_dslope_same.mpr (ha (S x))).tendsto.comp (hs.tendsto x)
    rw [dslope_same] at hh
    exact (hh.abs.mul_const M).mono_left nhdsWithin_le_nhds
  have hb' := (hasDerivAt_iff_tendsto_slope.mp (hb x).hasDerivAt).mono_left (nhdsLT_le_nhdsNE x)
  apply (not_le.mpr (hd x))
  apply le_of_tendsto_of_tendsto hb' ht
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx')] with y hy hyl
  change y < x at hy
  have hmax : A (S y)-B y ≤ A (S x)-B x := hm ⟨le_of_lt hyl,hy.le.trans hx.2⟩
  have he := sub_smul_dslope A (S x) (S y)
  rw [smul_eq_mul] at he
  have h1 : |A (S y)-A (S x)| ≤ M*(x-y)*|dslope A (S x) (S y)| := by
    rw [← he,abs_mul]
    have h2 := hl y x
    rw [abs_sub_comm y x,abs_of_pos (sub_pos.mpr hy)] at h2
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr hy)]
  linarith only [h1,hmax,neg_le_abs (A (S y)-A (S x))]

theorem crossing (hs : Continuous S)
    (hl : ∀ x y, |S x-S y| ≤ M*|x-y|) (hw : Continuous w) (hn : ∀ v, 0 ≤ w v)
    (hr : l < r) :
    (∫ v in S l..S r, w v) ≤ M * ∫ t in l..r, w (S t) := by
  by_contra! h
  let A := fun z => ∫ v in S l..z, w v
  let P := fun z => ∫ t in l..z, w (S t)
  let e := (A (S r)-M*P r)/(2*(r-l))
  have he : 0 < e := div_pos (sub_pos.mpr h) (by linarith)
  let B := fun z => M*P z+e*z
  have hd (x) : HasDerivAt A (w x) x := primitive hw _ _
  have hb (x) : HasDerivAt B (M*w (S x)+e) x := by
    simpa only [Function.comp_apply,mul_one] using
      ((primitive (hw.comp hs) l x).const_mul M).fun_add ((hasDerivAt_id' x).const_mul e)
  have hg (x) : |deriv A (S x)| *M < deriv B x := by
    rw [(hd _).deriv,(hb _).deriv,abs_of_nonneg (hn _)]
    linarith
  have hh := compare hs hl (fun x => (hd x).differentiableAt) (fun x => (hb x).differentiableAt) hg hr
  have h1 : e*(2*(r-l)) = A (S r)-M*P r := div_mul_cancel₀ _ (by linarith)
  have h2 : A (S l) = 0 := intervalIntegral.integral_same
  have h3 : P l = 0 := intervalIntegral.integral_same
  unfold B at hh
  rw [h2,h3] at hh
  linarith only [hh,h1,mul_pos he (sub_pos.mpr hr)]

end Wits.Gaussian.Gain

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11SpikeBasic

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace Spike
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S H G : ℝ → ℝ} {E : ℕ → Set ℝ} {s v w d L : ℝ}
open scoped Classical
def put (S : ℝ → ℝ) (D : Set ℝ) (v : ℝ) := D.piecewise (fun _ => v) S

theorem put_in (hi : x ∈ I) : put S I v x = v := piecewise_eq_of_mem _ _ _ hi
theorem put_out (hi : x ∉ I) : put S I v x = S x := piecewise_eq_of_notMem _ _ _ hi

theorem put_meas (hs : Measurable S) (hi : MeasurableSet I) (v : ℝ) :
    Measurable (put S I v) := measurable_const.piecewise hi hs

theorem put_dom (S : ℝ → ℝ) (I : Set ℝ) (v x : ℝ) :
    (put S I v x)^2 ≤ S x^2 + v^2 := by
  by_cases hi : x ∈ I
  · rw [put_in hi]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [put_out hi]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem put_finite (hs : Finite μ S) (hi : MeasurableSet I) (v : ℝ) :
    Finite μ (put S I v) := by
  have hm := put_meas hs.meas hi v
  refine ⟨hm, (hs.sq.add (integrable_const (v^2))).mono' (hm.pow_const 2).aestronglyMeasurable ?_⟩
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_sq]
  exact put_dom _ _ _ _

theorem uniform_growth (hs : Finite μ S) (v : ℝ) :
    ∃ B ≥ 0, ∀ I : Set ℝ, MeasurableSet I → ∀ y,
      |fitLaw μ (put S I v) y| ≤ 2*|y|+B := by
  refine ⟨Real.sqrt (∫ x, S x^2 + v^2 ∂μ),Real.sqrt_nonneg _,?_⟩
  intro I hi y
  have ht := put_finite hs hi v
  exact (ht.growth _).trans (add_le_add le_rfl (Real.sqrt_le_sqrt
    (integral_mono ht.sq (hs.sq.add (integrable_const _)) (put_dom _ _ _))))

theorem Rare.test (he : Rare μ S E L) (hs : Measurable S) (u : ℕ → ℝ)
    (hf : Continuous F) (hb : ∀ x, ‖F x‖ ≤ b) :
    Tendsto (fun n => ∫ x, F x ∂μ.map (put S (E n) (u n))) atTop
      (𝓝 (∫ x, F x ∂μ.map S)) := by
  simp_rw [integral_map (put_meas hs (he.meas _) _).aemeasurable hf.aestronglyMeasurable,
    integral_map hs.aemeasurable hf.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => b)
    (fun n => (hf.measurable.comp (put_meas hs (he.meas _) _)).aestronglyMeasurable)
    (integrable_const _) (fun _ => .of_forall fun _ => hb _) ?_
  filter_upwards [he.gone] with x hx
  exact tendsto_const_nhds.congr' (hx.mono fun _ hn => by simp only [put_out hn])

theorem Rare.refitted (he : Rare μ S E L) (hs : Finite μ S) (u : ℕ → ℝ) (y : ℝ) :
    Tendsto (fun n => fitLaw μ (put S (E n) (u n)) y) atTop (𝓝 (fitLaw μ S y)) := by
  letI := hs.law
  have hz := he.test hs.meas u (Wcont y) (b := 1)
    (fun x => by rw [Real.norm_eq_abs,abs_of_pos (Wpos y x)];exact Wle _ _)
  have hm := he.test hs.meas u (continuous_id.mul (Wcont y)) (b := 1+|y|) (by
    intro x
    try simp only [Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply]
    rw [id_eq,Real.norm_eq_abs,abs_mul,abs_of_pos (Wpos y x)]
    have h := abs_add_le (x-y) y
    rw [sub_add_cancel] at h
    linarith only [mul_le_mul_of_nonneg_right h (Wpos y x).le,weighted_abs y x,
      mul_le_mul_of_nonneg_left (Wle y x) (abs_nonneg y)])
  exact hm.div hz (Zpos _ _).ne'

theorem Rare.risk (he : Rare μ S E L) (hs : Finite μ S) (v x : ℝ) :
    Tendsto (fun n => R (fitLaw μ (put S (E n) v)) x) atTop (𝓝 (R (fitLaw μ S) x)) := by
  obtain ⟨B,hb,hg⟩ := uniform_growth hs v
  refine tendsto_integral_of_dominated_convergence (major (3*(|x|+1)+B))
    (fun n => (R_integrable (put_finite hs (he.meas n) v).posterior.cont
      hb (hg _ (he.meas n)) x).aestronglyMeasurable) (major_integrable _)
    (fun n => .of_forall fun z => risk_envelope hb (hg _ (he.meas n)) x x z (by simp)) ?_
  exact .of_forall fun z => ((he.refitted hs (fun _ => v) (x+z)).const_sub x).pow 2

end Spike

end Wits.Gaussian.V11

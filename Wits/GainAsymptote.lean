/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainDomination

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 500000
open Central
open Ramp
variable {p : Parameters} {T : ℝ → ℝ}

def weight (p : Parameters) (T : ℝ → ℝ) (v : ℝ) := charge p T (cut T v) v
def coeff (p : Parameters) (T : ℝ → ℝ) := ∫ v, weight p T v

theorem along {f : ℝ → ℝ → ℝ} (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2))
    {g : ℝ → ℝ} {a : ℝ} (hg : Tendsto g atTop (𝓝 a)) (v : ℝ) :
    Tendsto (fun L => f (g L) v) atTop (𝓝 (f a v)) :=
  (hf.tendsto (a,v)).comp (hg.prodMk_nhds (tendsto_const_nhds (x := v)))

theorem along_meas {f : ℝ → ℝ → ℝ} (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2))
    {g : ℝ → ℝ} (hg : Measurable g) : Measurable (fun v => f (g v) v) :=
  hf.measurable.comp (hg.prodMk (measurable_id : Measurable (id : ℝ → ℝ)))

theorem gain_limit_point (ht : T ∈ p.canonical) (v : ℝ) :
    Tendsto (fun L => charge p T (inv T L v) v) atTop (𝓝 (weight p T v)) :=
  along (f := charge p T) (charge_cont ht) (inv_limit ht v) v

theorem dom_inv (ht : T ∈ p.canonical) {L : ℝ} (hl : 2 < L) (v : ℝ) :
    ‖charge p T (inv T L v) v‖ ≤ bound p v := by
  have h := (target ht).envelope hl (inv T L v)
  rw [right_inv ht hl] at h
  exact dominated ht h

theorem weight_int (ht : T ∈ p.canonical) : Integrable (weight p T) := by
  have hm : Measurable (weight p T) :=
    along_meas (f := charge p T) (charge_cont ht) (cut_mono ht).measurable
  apply (bound_int p).mono' hm.aestronglyMeasurable
  refine .of_forall fun v => ?_
  apply le_of_tendsto (gain_limit_point ht v).norm
  filter_upwards [eventually_gt_atTop (2:ℝ)] with L hl
  exact dom_inv ht hl v

theorem coeff_nn (ht : T ∈ p.canonical) : 0 ≤ coeff p T :=
  integral_nonneg fun _ => charge_nn ht _ _

theorem ramp_limit (ht : T ∈ p.canonical) :
    Tendsto (fun L => L*(p.cost (S T L) (p.fit T)-p.optimum)) atTop (𝓝 (coeff p T)) := by
  have hm : ∀ᶠ L in atTop, AEStronglyMeasurable
      (fun v => charge p T (inv T L v) v) volume := by
    filter_upwards [eventually_gt_atTop (2:ℝ)] with L hl
    exact (along_meas (f := charge p T) (charge_cont ht) (inv_strict ht hl).monotone.measurable).aestronglyMeasurable
  have hd : ∀ᶠ L in atTop, ∀ᵐ v ∂volume, ‖charge p T (inv T L v) v‖ ≤ bound p v := by
    filter_upwards [eventually_gt_atTop (2:ℝ)] with L hl
    exact .of_forall (dom_inv ht hl)
  refine (tendsto_integral_filter_of_dominated_convergence (F := fun L v => charge p T (inv T L v) v) (f := weight p T) (bound p) hm hd (bound_int p)
    (.of_forall (gain_limit_point ht))).congr' ?_
  filter_upwards [eventually_gt_atTop (2:ℝ)] with L hl
  exact (substitution ht hl).symm

end Wits.Gaussian.Gain

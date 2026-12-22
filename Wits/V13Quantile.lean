/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpUniform
public import Wits.V13Gain

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit
open Sharp
def cdf (ν : Measure ℝ) (v : ℝ) := ν.real (Iic v)
def invCDF (ν : Measure ℝ) (t : ℝ) := sInf {v | t ≤ cdf ν v}
def ordered (p : Parameters) (ν : Measure ℝ) (x : ℝ) := invCDF ν (rankP p x)
variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

theorem cdf_mono : Monotone (cdf ν) := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

theorem cdf_high : Tendsto (cdf ν) atTop (𝓝 1) := by
  have hsimpa := 
    (ENNReal.tendsto_toReal (measure_ne_top ν univ)).comp (tendsto_measure_Iic_atTop ν)

  simp [cdf,Measure.real] at hsimpa
  exact hsimpa
theorem cdf_limit {l : Filter ℝ} [l.IsCountablyGenerated] (f : ℝ → ℝ)
    (hl : ∀ x, ∀ᶠ n in l, (Iic n).indicator (1 : ℝ → ℝ) x = f x) :
    Tendsto (cdf ν) l (𝓝 (∫ x, f x ∂ν)) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := l)
    (F := fun n => (Iic n).indicator (1 : ℝ → ℝ)) (f := f) (fun _ => 1)
    (.of_forall fun _ => (measurable_one.indicator measurableSet_Iic).aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun x => by by_cases hx : x ≤ n <;> simp [hx])
    (integrable_const _) (.of_forall fun x => tendsto_const_nhds.congr' ((hl x).mono fun _ h => h.symm))
  have hsimpa := h

  simp only [integral_indicator_one measurableSet_Iic,cdf] at hsimpa
  exact hsimpa
theorem cdf_low : Tendsto (cdf ν) atBot (𝓝 0) := by
  have h := cdf_limit ν (l := atBot) (fun _ => 0) (fun x => by
    filter_upwards [eventually_lt_atBot x] with n hn
    simp [not_le.mpr hn])
  simpa using h

theorem cdf_right (x : ℝ) : Tendsto (cdf ν) (𝓝[>] x) (𝓝 (cdf ν x)) := by
  have h := cdf_limit ν (l := 𝓝[>] x) ((Iic x).indicator (1 : ℝ → ℝ)) (fun z => by
    rcases le_or_gt z x with hz|hz
    · filter_upwards [self_mem_nhdsWithin] with n hn
      simp [hz,hz.trans (le_of_lt (show x < n from hn))]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz)] with n hn
      simp [not_le.mpr hz,not_le.mpr (show n < z from hn)])
  simpa only [integral_indicator_one measurableSet_Iic,cdf] using h

theorem inv_iff {t : ℝ} (ht : t ∈ unitI) (v : ℝ) :
    invCDF ν t ≤ v ↔ t ≤ cdf ν v := by
  let D := {x | t ≤ cdf ν x}
  obtain ⟨a,ha⟩ := ((cdf_low ν).eventually (gt_mem_nhds ht.1)).exists
  obtain ⟨b,hb⟩ := ((cdf_high ν).eventually (lt_mem_nhds ht.2)).exists
  have hb' : D.Nonempty := ⟨b,le_of_lt hb⟩
  have ha' : BddBelow D := ⟨a,fun x hx => le_of_not_ge
    (fun h => (not_le.mpr (show cdf ν a < t from ha)) (le_trans hx (cdf_mono ν h)))⟩
  constructor
  · intro h
    apply ge_of_tendsto (cdf_right ν v)
    filter_upwards [self_mem_nhdsWithin] with w hw
    obtain ⟨u,hu,hu'⟩ := exists_lt_of_csInf_lt hb' (lt_of_le_of_lt h (show v < w from hw))
    exact le_trans hu (cdf_mono ν hu'.le)
  exact fun h => csInf_le ha' (show v ∈ D from h)

theorem ordered_mono (p : Parameters) : Monotone (ordered p ν) := by
  intro x y hxy
  unfold ordered
  rw [inv_iff ν (rank_mem p x)]
  exact ((rank_strict p).monotone hxy).trans
    ((inv_iff ν (rank_mem p y) _).mp le_rfl)
end Refit

end Wits.Gaussian.V13

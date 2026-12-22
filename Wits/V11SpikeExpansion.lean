/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11SpikePrice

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
abbrev Actions (μ : Measure ℝ) := Lp ℝ 2 μ
abbrev Linear (μ : Measure ℝ) := Actions μ →L[ℝ] ℝ
abbrev Bilinear (μ : Measure ℝ) := Actions μ →L[ℝ] Linear μ

omit [IsProbabilityMeasure μ] in
theorem Finite.lp (hs : Finite μ S) : MemLp S 2 μ :=
  (memLp_two_iff_integrable_sq hs.meas.aestronglyMeasurable).mpr hs.sq

def changeSq (μ : Measure ℝ) (S T : ℝ → ℝ) := ∫ x, (T x-S x)^2 ∂μ

def inc (hs : Finite μ S) (ht : Finite μ T) : Actions μ :=
  ht.lp.toLp T - hs.lp.toLp S

def model (D : Linear μ) (B : Bilinear μ) (u : Actions μ) := D u + B u u / 2

def HasExpansion (μ : Measure ℝ) [IsProbabilityMeasure μ] (K : ℝ) {S : ℝ → ℝ}
    (hs : Finite μ S) :=
  ∃ (D : Linear μ) (B : Bilinear μ), ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (T : ℝ → ℝ) (ht : Finite μ T), changeSq μ S T < δ →
      |reduced μ K T - reduced μ K S - model D B (inc hs ht)| ≤ ε * changeSq μ S T

theorem indicator_lp (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : MeasurableSet I) :
    MemLp (I.indicator (fun _ => (1:ℝ))) 2 μ := (memLp_const _).indicator hi.nullMeasurableSet
def step (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : MeasurableSet I) : Actions μ :=
  (indicator_lp μ hi).toLp _

theorem inc_line (hs : Finite μ S) (hi : MeasurableSet I) (s d : ℝ) :
    inc hs (put_finite hs hi (s+d)) =
      inc hs (put_finite hs hi s) + d • step μ hi := by
  unfold inc step
  rw [sub_add_eq_add_sub,← MemLp.toLp_const_smul,← MemLp.toLp_add]
  apply congrArg (fun t => t - hs.lp.toLp S)
  apply MemLp.toLp_congr
  filter_upwards with x
  by_cases hh : x ∈ I
  · simp [put_in hh,indicator_of_mem hh]
  simp [put_out hh,indicator_of_notMem hh]

theorem model_gap (D : Linear μ) (B : Bilinear μ) (hs : Finite μ S) (hi : MeasurableSet I)
    (s d : ℝ) :
    gap (fun v => model D B (inc hs (put_finite hs hi v))) s d =
      d^2 * B (step μ hi) (step μ hi) := by
  simp only [gap,model]
  rw [sub_eq_add_neg s d,inc_line hs hi s d,inc_line hs hi s (-d)]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

end Spike

end Wits.Gaussian.V11

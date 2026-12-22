/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13QuantileSlope
public import Wits.Strictness
public import Wits.CellLoss

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit
open Sharp
def mass (p : Parameters) (B : ℝ → ℝ) (v : ℝ) := cdf (p.source.map B) v
def state (p : Parameters) (B : ℝ → ℝ) (v : ℝ) := quant p (mass p B v)

structure Response (p : Parameters) (A B : ℝ → ℝ) : Prop where
  input : Signal p A
  output : Signal p B
  best : ∀ x, Last (p.k^2) (R (p.fit A)) x (B x)

theorem response_exists (ha : Signal p A) : ∃ B, Response p A B := by
  obtain ⟨B,hb,had,_⟩ := excess_formula p.Kpos p.source_moment.1 (fit_ok ha)
  exact ⟨B,ha,signal_sq had,hb⟩

namespace Response
variable (h : Response p A B)
include h
theorem opt (x : ℝ) : Opt (p.k^2) (R (p.fit A)) x (B x) := (h.best x).1

theorem smooth : Continuous (R (p.fit A)) := by
  letI : IsProbabilityMeasure (p.source.map A) := (Measure.isProbabilityMeasure_map_iff h.input.1.aemeasurable).mpr inferInstance
  exact posterior_risk_cont (signal_moment p.source_moment.1 (fit_ok h.input)).2.1

theorem strict : StrictMono B := by
  letI : IsProbabilityMeasure (p.source.map A) := (Measure.isProbabilityMeasure_map_iff h.input.1.aemeasurable).mpr inferInstance
  exact strict_posterior (signal_moment p.source_moment.1 (fit_ok h.input)).2.1 p.Kpos h.opt

theorem unbounded : Tendsto B atTop atTop ∧ Tendsto B atBot atBot :=
  chosen_unbounded p.Kpos h.opt

theorem mass_mono : Monotone (mass p B) := by
  letI : IsProbabilityMeasure (p.source.map B) := (Measure.isProbabilityMeasure_map_iff h.output.1.aemeasurable).mpr inferInstance
  exact cdf_mono _

theorem mass_at (x : ℝ) : mass p B (B x) = rankP p x := by
  have he : B ⁻¹' Iic (B x) = Iic x := Set.ext fun _ => h.strict.le_iff_le
  rw [mass,cdf,Measure.real,Measure.map_apply h.output.1 measurableSet_Iic,he]
  exact source_cdf p x

theorem mass_between (v : ℝ) : mass p B v ∈ unitI := by
  obtain ⟨x,hx⟩ := (h.unbounded.2.eventually (eventually_le_atBot v)).exists
  obtain ⟨y,hy⟩ := (h.unbounded.1.eventually (eventually_ge_atTop v)).exists
  have h1 := h.mass_mono hx
  have h2 := h.mass_mono hy
  rw [h.mass_at] at h1 h2
  exact ⟨(rank_mem p x).1.trans_le h1,h2.trans_lt (rank_mem p y).2⟩

theorem state_read (v : ℝ) : rankP p (state p B v) = mass p B v :=
  rank_quant p (h.mass_between v)
theorem state_at (x : ℝ) : state p B (B x) = x := by rw [state,h.mass_at,quant_rank]

theorem state_mono : Monotone (state p B) := by
  intro u v huv
  rw [← (rank_strict p).le_iff_le,h.state_read,h.state_read]
  exact h.mass_mono huv

theorem below {v : ℝ} (hx : x < state p B v) : B x < v :=
  lt_of_not_ge fun hv => (not_le.mpr hx) ((h.state_mono hv).trans_eq (h.state_at x))

theorem above {v : ℝ} (hx : state p B v < x) : v < B x :=
  lt_of_not_ge fun hv => (not_le.mpr hx) ((h.state_at x).symm.le.trans (h.state_mono hv))

theorem state_cont : Continuous (state p B) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨y,hx',hy⟩ := exists_between hx
    filter_upwards [lt_mem_nhds (h.below hy)] with u hu
    exact hx'.trans_le ((h.state_at y).symm.le.trans (h.state_mono (le_of_lt hu)))
  intro x hx
  obtain ⟨y,hy,hx'⟩ := exists_between hx
  filter_upwards [gt_mem_nhds (h.above hy)] with u hu
  exact lt_of_le_of_lt ((h.state_mono (le_of_lt hu)).trans_eq (h.state_at y)) hx'

theorem bracket (v : ℝ) :
    v ∈ Icc (sSup (B '' Iio (state p B v))) (B (state p B v)) := by
  refine ⟨csSup_le (nonempty_Iio.image B) ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (h.below hx).le
  apply ge_of_tendsto (right_continuous p.Kpos h.smooth h.best (state p B v))
  filter_upwards [self_mem_nhdsWithin] with x hx using (h.above hx).le
end Response
end Refit

end Wits.Gaussian.V13

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpTraces

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}

open Central
def posQ (p : Parameters) {T : ℝ → ℝ} (c : jumps T) := rankP p c.1
def amp2 (p : Parameters) (T : ℝ → ℝ) (i : Bool) (c : jumps T) :=
  dist2 i (p.fit T) (T c.1) (leftSignal T c.1)
def E1 (p : Parameters) (T : ℝ → ℝ) (c : jumps T) (r : ℝ) :=
  ∫ u in loB (posQ p c) r, costQ p T r u
def B1 (p : Parameters) (T : ℝ → ℝ) (i : Bool) (c : jumps T) (r : ℝ) :=
  ∫ u in loB (posQ p c) r, actQ p T i r u

theorem legal_eventually {s : ℝ} (hs : s ∈ unitI) : ∀ᶠ t in 𝓝[≥] (0:ℝ), legal s t := by
  filter_upwards [eventually_mem_nhdsWithin,
    (nhdsWithin_le_nhds (gt_mem_nhds hs.1) : Iio s ∈ 𝓝[≥] (0:ℝ)),
    (nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.mpr hs.2)) : Iio (1-s) ∈ 𝓝[≥] (0:ℝ))]
    with t h0 h1 h2
  exact ⟨h0,sub_pos.mpr h1,by linarith [show t < 1-s from h2]⟩

theorem jump_cost_limit (ht : T ∈ p.canonical) (c : jumps T) :
    Tendsto (fun r => E1 p T c r / r^2) (𝓝[>] 0)
      (𝓝 (2*p.k^2*width c/dens p c.1)) := by
  have hl : ∀ᶠ r in 𝓝[>] (0:ℝ), legal (posQ p c) r :=
    (legal_eventually (rank_mem p c.1)).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hi := hl.mono fun r hr => (net_int ht hr).1.div_const r
  have hh : Tendsto (fun z => costQ p T z.1 z.2/z.1) (thin (posQ p c))
      (𝓝 (2*p.k^2*width c/dens p c.1)) := by
    obtain ⟨hl',hr'⟩ := thin_traces ht c.1
    have he := ((thin_slope p c.1).const_mul (2*p.k^2)).mul (hr'.sub hl')
    rw [show 2*p.k^2*width c/dens p c.1 =
      2*p.k^2*(dens p c.1)⁻¹*(T c.1-leftSignal T c.1) by unfold width;ring]
    exact he.congr' (.of_forall fun z => by unfold costQ;ring)
  have h := thin_average (G := fun r u => costQ p T r u/r) hi hh
  simpa only [E1,integral_div,div_div_eq_mul_div,div_div,←sq] using h

theorem jump_act_limit (ht : T ∈ p.canonical) (c : jumps T) (i : Bool) :
    Tendsto (fun r => B1 p T i c r/r) (𝓝[>] 0) (𝓝 (2*amp2 p T i c)) := by
  have hl : ∀ᶠ r in 𝓝[>] (0:ℝ), legal (posQ p c) r :=
    (legal_eventually (rank_mem p c.1)).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hi := hl.mono fun r hr => (net_int ht hr).2 i
  obtain ⟨hl',hr'⟩ := thin_traces ht c.1
  apply thin_average (G := actQ p T i) hi
  exact (((dist_cont ht i).tendsto _).comp (hr'.prodMk_nhds hl')).const_mul 2

end Wits.Gaussian.Sharp

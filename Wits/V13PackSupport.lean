/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackExp
public import Wits.CentralAggregate

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

open Dual
variable {T : ℝ → ℝ}

theorem support_full (μ : Measure ℝ) : ∀ᵐ u ∂μ, supports μ u := by
  let F := {U : Set ℝ // IsOpen U ∧ μ U = 0}
  obtain ⟨s,hs,he⟩ := TopologicalSpace.isOpen_iUnion_countable (fun i : F => i.val)
    (fun i => i.property.1)
  have h : ∀ᵐ u ∂μ, ∀ i ∈ s, u ∉ i.val := by
    rw [ae_ball_iff hs]
    intro i _
    have hsimpa := i.property.2
    try simp only [ae_iff,not_not] at hsimpa ⊢
    exact hsimpa
  filter_upwards [h] with x hx
  intro U hu hU hz
  have hx' : x ∈ ⋃ i : F, i.val := mem_iUnion.mpr ⟨⟨U,hu,hz⟩,hU⟩
  rw [← he] at hx'
  obtain ⟨i,hi,ht⟩ := mem_iUnion₂.mp hx'
  exact hx i hi ht

def lowSet (p : Parameters) (T : ℝ → ℝ) (d : ℝ) :=
  {u | supports (p.source.map T) u} ∩ level (p.fit T) (p.k^2) (d^2/2)
def pts (p : Parameters) (T : ℝ → ℝ) (d : ℝ) :=
  reps (p.fit T) (lowSet p T d) 1
def charge (p : Parameters) (T : ℝ → ℝ) (d x : ℝ) := W (pts p T d) (d^2/4) x
def excess (p : Parameters) (T : ℝ → ℝ) (d x u : ℝ) :=
  C (p.k^2) 1*((x-u)^2+R (p.fit T) u/(2*p.k^2))-charge p T d x

theorem criteria (ha : 0 < a) (ha2 : 16 ≤ a^2) (he : a^2 = Real.log (1/p.k))
    (ht : Admissible p.source T (p.fit T)) :
    Criteria (p.fit T) (p.k^2) 1 (sep a) (sep a^2/2) (lowSet p T (sep a)) := by
  obtain ⟨h1,h2⟩ := sep_tail ha ha2
  rw [Wide.scale p.hk he] at h1
  have h := at_level ht (show (0:ℝ)<1 by norm_num) (show 2*1 < sep a by
    linarith [(choices ha ha2).2.2.1]) (A := sep a^2/2) (by linarith)
  exact {h with closed := (Central.closed_support _).inter h.closed,
                low := fun _ hu => h.low _ hu.2}

theorem H_nonneg (ha : 0 < a) (ha2 : 16 ≤ a^2) (he : a^2 = Real.log (1/p.k))
    (ht : Admissible p.source T (p.fit T)) (x : ℝ) (hu : supports (p.source.map T) u) :
    0 ≤ excess p T (sep a) x u :=
  sub_nonneg.mpr (slack (criteria ha ha2 he ht) (by linarith : sep a^2/4 ≤ sep a^2/2/2)
    (fun h => ⟨hu,h⟩) x)
end Wits.Gaussian.V13.Fin.Pack

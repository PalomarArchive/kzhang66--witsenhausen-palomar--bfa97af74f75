/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11CompactBranch

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

def beforeVal (T : ℝ → ℝ) (x : ℝ) := sSup (T '' Iio x)
def jumpAt (T : ℝ → ℝ) (x : ℝ) := beforeVal T x < T x

theorem no_jump_continuity (hk : 0 < K) (hc : Continuous Q)
    (ht : ∀ x, Last K Q x (T x)) (hn : ¬jumpAt T x) : ContinuousAt T x := by
  have hm := mono_choice hk fun y => (ht y).1
  have h1 : Tendsto T (𝓝[<] x) (𝓝 (beforeVal T x)) := hm.tendsto_nhdsLT x
  have he : beforeVal T x = T x := le_antisymm ((ht x).2 _
    (least_trace hk hc (fun y => (ht y).1) x).1) (le_of_not_gt hn)
  rw [he] at h1
  exact continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iio_iff_Iic.mp h1,
      continuousWithinAt_Ioi_iff_Ici.mp (right_continuous hk hc ht x)⟩

theorem gap_jump (hk : 0 < K) (hc : Continuous Q)
    (ht : ∀ x, Last K Q x (T x)) (hab : a < b)
    (ha : T a < z) (hb : z < T b) (hg : ∀ x ∈ Icc a b, T x ≠ z) :
    ∃ x ∈ Icc a b, jumpAt T x := by
  by_contra! hn
  have hcont : ContinuousOn T (Icc a b) :=
    fun x hx => (no_jump_continuity hk hc ht (hn x hx)).continuousWithinAt
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hab.le hcont (show z ∈ Icc (T a) (T b) from ⟨ha.le,hb.le⟩)
  exact hg y hy he

theorem jump_straddles (hk : 0 < K) (hc : Continuous Q)
    (ht : ∀ x, Last K Q x (T x)) {I J : Set ℝ}
    (h1 : injective_chart K Q I) (h2 : injective_chart K Q J)
    (hl : ∀ y ∈ I, y < z) (hr : ∀ y ∈ J, z < y)
    (hf : ∀ v, Opt K Q x v → v ∈ I ∪ J) (hx : jumpAt T x) :
    beforeVal T x < z ∧ z < T x := by
  have h3 : Opt K Q x (beforeVal T x) := (least_trace hk hc (fun y => (ht y).1) x).1
  have h4 := (ht x).1
  rcases hf _ h3 with l|l <;> rcases hf _ h4 with r|r
  · exact False.elim ((ne_of_lt hx) (h1.2 _ _ _ l r h3 h4))
  · exact ⟨hl _ l,hr _ r⟩
  · exact False.elim ((not_lt.mpr (le_of_lt hx)) ((hl _ r).trans (hr _ l)))
  · exact False.elim ((ne_of_lt hx) (h2.2 _ _ _ l r h3 h4))

theorem crossing_unique (hk : 0 < K) (hc : Continuous Q) (ht : ∀ x, Last K Q x (T x))
    (h : ∀ x ∈ I, jumpAt T x → beforeVal T x < z ∧ z < T x) :
    {x ∈ I | jumpAt T x}.Subsingleton := by
  have ne {x y} (h1 : x ∈ I) (hx : jumpAt T x) (h2 : y ∈ I) (hy : jumpAt T y)
      (hlt : x < y) : False := by
    have hm : T x ≤ beforeVal T y := ordered hk hlt (ht x).1
      (least_trace hk hc (fun t => (ht t).1) y).1
    exact (not_lt.mpr hm) (((h y h2 hy).1).trans (h x h1 hx).2)
  intro x hx y hy
  exact le_antisymm (le_of_not_gt (ne hy.1 hy.2 hx.1 hx.2))
    (le_of_not_gt (ne hx.1 hx.2 hy.1 hy.2))

end Wits.Gaussian.V11

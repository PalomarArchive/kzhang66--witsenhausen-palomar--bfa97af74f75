/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainChange

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
open Trace
variable {p : Parameters} {T : ℝ → ℝ} {x v : ℝ}

def jumps (T : ℝ → ℝ) := {x | leftSignal T x < T x}
def skipped (T : ℝ → ℝ) (x : ℝ) := Ioo (leftSignal T x) (T x)

theorem jumps_count (ht : T ∈ p.canonical) : (jumps T).Countable := by
  refine (target ht).inc.monotone.countable_not_continuousAt.mono ?_
  intro x hx hc
  exact (show leftSignal T x < T x from hx).ne
    (Remote.contact_at_continuity ht (EventuallyEq.rfl : T =ᵐ[p.source] T) hc).symm

theorem cut_inside (ht : T ∈ p.canonical) (hv : v ∈ skipped T x) : cut T v = x := by
  refine (cut_le ht v x).mpr hv.2.le |>.antisymm (le_of_not_gt fun hh => ?_)
  have h1 : v ≤ T (cut T v) := (cut_le ht v _).mp le_rfl
  have hm := (target ht).inc.monotone
  have h2 : T (cut T v) ≤ leftSignal T x :=
    le_csSup (hm.map_bddAbove bddAbove_Iio) ⟨_,hh,rfl⟩
  exact not_le.mpr hv.1 (h1.trans h2)

theorem cut_range (ht : T ∈ p.canonical) (v : ℝ) :
    v ∈ Icc (leftSignal T (cut T v)) (T (cut T v)) := by
  refine ⟨csSup_le (nonempty_Iio.image _) ?_,(cut_le ht v _).mp le_rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact le_of_not_gt (fun hh => not_le.mpr hx ((cut_le ht v x).mpr hh.le))

theorem endpoint_zero (ht : T ∈ p.canonical) (x : ℝ) :
    charge p T x (leftSignal T x) = 0 ∧ charge p T x (T x) = 0 := by
  simp only [charge,leftSignal,Remote.score,(p.branch_conditions ht x).2,sub_self,mul_zero,and_self]

theorem cut_zero (ht : T ∈ p.canonical)
    (hv : v ∉ ⋃ c : jumps T, skipped T c.1) : charge p T (cut T v) v = 0 := by
  obtain ⟨hl,hr⟩ := cut_range ht v
  rcases hl.eq_or_lt with he|he
  · exact congrArg (charge p T (cut T v)) he.symm |>.trans (endpoint_zero ht _).1
  rcases hr.eq_or_lt with he'|he'
  · exact congrArg (charge p T (cut T v)) he' |>.trans (endpoint_zero ht _).2
  exact False.elim (hv (mem_iUnion.mpr ⟨⟨_,he.trans he'⟩,he,he'⟩))

theorem disjoint_skips (ht : T ∈ p.canonical) :
    Pairwise (fun i j : jumps T => Disjoint (skipped T i.1) (skipped T j.1)) := by
  intro i j hij
  exact disjoint_left.mpr fun _ h1 h2 =>
    hij (Subtype.ext ((cut_inside ht h1).symm.trans (cut_inside ht h2)))

end Wits.Gaussian.Gain

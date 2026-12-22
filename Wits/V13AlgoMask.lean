/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoCells

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

variable {L : ℕ → Band} {x : ℝ}

def atRat (C : Finset ℚ) (x : ℚ) (i : ↥C) : Bool := decide (x ≤ i.val)

def mask (C : Finset ℚ) (j : ↥C → Bool) (I Y : Band) : Band :=
  if atRat C I.lo = atRat C I.hi then
    if atRat C I.lo = j then Y else Band.fixed 0
  else ⟨0,Y.hi⟩

theorem side_test (C : Finset ℚ) (u : ℚ) :
    atRat C u = address C (u:ℝ) := by
  funext i
  simp [atRat,address]

theorem same_side (C : Finset ℚ) (x : ℝ) (n : ℕ)
    (h : atRat C (cellBox x n).lo = atRat C (cellBox x n).hi) :
    atRat C (cellBox x n).lo = address C x := by
  rw [side_test,side_test] at h
  rw [side_test]
  funext i
  have hh := congrFun h i
  simp only [address,decide_eq_decide] at hh ⊢
  exact ⟨fun hl => (box_in x n).2.trans (hh.mp hl),fun hu => (box_in x n).1.trans hu⟩

theorem eventually_side (C : Finset ℚ) (hx : ∀ i : ↥C, x ≠ (i.val:ℝ))
    {f : ℕ → ℚ} (h : Tendsto (fun n => (f n:ℝ)) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, atRat C (f n) = address C x := by
  simp only [funext_iff]
  apply eventually_all.mpr
  intro i
  rcases lt_or_gt_of_ne (hx i) with hl|hu
  · filter_upwards [h.eventually (gt_mem_nhds hl)] with n hn
    rw [side_test]
    simp [address,hl.le,hn.le]
  filter_upwards [h.eventually (lt_mem_nhds hu)] with n hn
  rw [side_test]
  simp only [address,not_le.mpr hu,not_le.mpr hn]

theorem tracks_mask (C : Finset ℚ) (j : ↥C → Bool) {y : ℝ}
    (hx : ∀ i : ↥C, x ≠ (i.val:ℝ)) (hl : Tracks L y) (hy : 0 ≤ y) :
    Tracks (fun n => mask C j (cellBox x n) (L n)) ((region C j).indicator (fun _ => y) x) := by
  have hs := (eventually_side C hx (f := fun n => (cellBox x n).lo) (box_tracks x).low).and
    (eventually_side C hx (f := fun n => (cellBox x n).hi) (box_tracks x).high)
  by_cases h : x ∈ region C j
  · rw [indicator_of_mem h]
    constructor
    · intro i
      unfold mask
      split
      · rename_i he
        rw [if_pos ((same_side C x i he).trans h)]
        exact hl.left i
      simpa using hy
    · intro i
      unfold mask
      split
      · rename_i he
        rw [if_pos ((same_side C x i he).trans h)]
        exact hl.right i
      exact hl.right i
    · apply hl.low.congr'
      filter_upwards [hs] with i hi
      simp [mask,hi.1,hi.2,show address C x = j from h]
    apply hl.high.congr'
    filter_upwards [hs] with i hi
    simp [mask,hi.1,hi.2,show address C x = j from h]
  rw [indicator_of_notMem h]
  have hj : address C x ≠ j := h
  constructor
  · intro i
    unfold mask
    split
    · rename_i he
      simp [same_side C x i he,hj,Band.fixed]
    simp
  · intro i
    unfold mask
    split
    · rename_i he
      simp [same_side C x i he,hj,Band.fixed]
    exact hy.trans (hl.right i)
  · apply tendsto_const_nhds.congr'
    filter_upwards [hs] with i hi
    simp [mask,hi.1,hi.2,hj,Band.fixed]
  apply tendsto_const_nhds.congr'
  filter_upwards [hs] with i hi
  simp [mask,hi.1,hi.2,hj,Band.fixed]

end Wits.Gaussian.V13.Knots.Algo

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Panels

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.Inverse
variable {p : Parameters} {q r x y t L M : ℝ} {g A B : ℝ → ℝ}
variable {z w u v : ℂ}
open V13.Refit
variable {a b d : ℝ}
open V13.Knots
open Central
variable {j : ℤ}
variable {l c e f : ℝ} {S T : ℝ → ℝ} {C D : Finset ℝ} {n m : ℕ}
open Function
open V11

def splice (c : ℝ) (S T : ℝ → ℝ) (x : ℝ) := if x ≤ c then S x else T x
def newCuts (c : ℝ) (C D : Finset ℝ) := insert c (C ∪ D)

theorem new_count (c : ℝ) (C D : Finset ℝ) :
    (newCuts c C D).card + 1 ≤ (C.card+1)+(D.card+1) := by
  have hh := Finset.card_insert_le c (C ∪ D)
  have hu := Finset.card_union_le C D
  unfold newCuts
  omega

theorem inside_mono (he : inside D l t = ∅) (hc : C ⊆ D) :
    inside C l t = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx',h1,h2⟩ := Finset.mem_filter.mp hx
  exact no_cut he ⟨h1,h2⟩ (hc hx')

theorem Panel.join (hs : Panel l c a b S C) (ht : Panel c t d e T D)
    (hl : l < c) (hr : c < t) (hb : b ≤ d) :
    Panel l t a e (splice c S T) (newCuts c C D) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y hxy
    unfold splice
    split_ifs with hx hy hy'
    · exact hs.inc hxy
    · exact (hs.mem x).2.trans (hb.trans (ht.mem y).1)
    · exact (hx (hxy.trans hy')).elim
    · exact ht.inc hxy
  · intro x hx
    rw [splice,if_pos (hx.trans hl.le),hs.left _ hx]
  · intro x hx
    rw [splice,if_neg (not_le.mpr (hr.trans_le hx)),ht.right _ hx]
  · intro i j hi hij hj he
    by_cases hj' : j ≤ c
    · obtain ⟨y,z,hz⟩ := hs.pieces i j hi hij hj' (inside_mono he
        (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))
      refine ⟨y,z,fun x hx => ?_⟩
      rw [splice,if_pos (hx.2.le.trans hj'),hz _ hx]
    · have hi' : c ≤ i := le_of_not_gt fun hh =>
        no_cut he ⟨hh,not_le.mp hj'⟩ (Finset.mem_insert_self _ _)
      obtain ⟨y,z,hz⟩ := ht.pieces i j hi' hij hj (inside_mono he
        (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)))
      refine ⟨y,z,fun x hx => ?_⟩
      rw [splice,if_neg (not_le.mpr (hi'.trans_lt hx.1)),hz _ hx]

theorem Panel.extend (hs : Panel l t a b S C) :
    affineAway S (insert l (insert t C)) := by
  intro i j hij he
  by_cases hj : j ≤ l
  · exact ⟨a,0,fun x hx => by rw [hs.left x (hx.2.le.trans hj),zero_mul,add_zero]⟩
  by_cases hi : t ≤ i
  · exact ⟨b,0,fun x hx => by rw [hs.right x (hi.trans hx.1.le),zero_mul,add_zero]⟩
  exact hs.pieces i j
    (le_of_not_gt fun hh => no_cut he ⟨hh,not_le.mp hj⟩ (Finset.mem_insert_self _ _))
    hij (le_of_not_gt fun hh => no_cut he ⟨not_le.mp hi,hh⟩
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    (inside_mono he (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))

end Wits.Gaussian.V14

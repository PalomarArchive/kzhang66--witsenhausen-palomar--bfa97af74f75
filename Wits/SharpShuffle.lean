/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpBlocks

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {ι : Type} {C : Finset ι} {a t : ι → ℝ} {w : ℝ → ℝ}

def separate (C : Finset ι) (a t : ι → ℝ) :=
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (partB (a i) (t i)) (partB (a j) (t j))

structure Shuffle (C : Finset ι) (a t : ι → ℝ) (w : ℝ → ℝ) : Prop where
  law : MeasurePreserving w U U
  onB : ∀ i ∈ C, ∀ x ∈ partB (a i) (t i), w x = flipB (a i) (t i) x
  offB : ∀ x, (∀ i ∈ C, x ∉ partB (a i) (t i)) → w x = x

theorem shuffle_exists (hl : ∀ i ∈ C, legal (a i) (t i)) (hs : separate C a t) :
    ∃ w, Shuffle C a t w := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    exact ⟨id,⟨measurable_id,Measure.map_id⟩,by simp,fun _ _ => rfl⟩
  | @insert i C hi ih =>
    have hI : i ∈ insert i C := Finset.mem_insert_self ..
    have inc : ∀ j ∈ C, j ∈ insert i C := fun j => Finset.mem_insert_of_mem
    obtain ⟨v,hv⟩ := ih (fun j hj => hl j (inc j hj)) (fun j hj k hk =>
      hs j (inc j hj) k (inc k hk))
    refine ⟨flipB (a i) (t i) ∘ v,(flip_push (hl i hI)).comp hv.law,?_,?_⟩
    · intro j hj x hx
      rw [Function.comp_apply]
      rcases Finset.mem_insert.mp hj with rfl|hj'
      · rw [hv.offB x (fun k hk h => disjoint_left.mp
          (hs j hI k (inc k hk) (by rintro rfl;contradiction)) hx h)]
      have hn : v x ∈ partB (a j) (t j) := by
        rw [hv.onB j hj' x hx]
        rcases hx with hx|hx
        · rw [flip_low hx]
          exact .inr ⟨by linarith [hx.1],by linarith [hx.2]⟩
        rw [flip_high hx]
        exact .inl ⟨by linarith [hx.1],by linarith [hx.2]⟩
      rw [flip_none (show v x ∉ partB (a i) (t i) from fun h =>
        disjoint_left.mp (hs i hI j hj (by rintro rfl;contradiction)) h hn),hv.onB j hj' x hx]
    intro x hx
    rw [Function.comp_apply,hv.offB x (fun j hj => hx j (inc j hj)),flip_none (hx i hI)]

theorem shuffle_sum (hs : separate C a t) (hw : Shuffle C a t w)
    {G : ℝ → ℝ → ℝ} (gz : ∀ u, G u u = 0) (x : ℝ) :
    G x (w x) = ∑ i ∈ C, (partB (a i) (t i)).indicator (fun u => G u (w u)) x := by
  classical
  by_cases he : ∃ i ∈ C, x ∈ partB (a i) (t i)
  · obtain ⟨i,hi,hx⟩ := he
    rw [Finset.sum_eq_single_of_mem i hi,indicator_of_mem hx]
    exact fun j hj h => indicator_of_notMem (fun h' => disjoint_left.mp (hs j hj i hi h) h' hx) _
  push_neg at he
  rw [Finset.sum_eq_zero (fun i hi => indicator_of_notMem (he i hi) _),hw.offB x he,gz]

end Wits.Gaussian.Sharp

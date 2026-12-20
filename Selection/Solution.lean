/- Palomar migration of the selection step already proved in v14 Search.lean.
   This comparison covers the abstract search, not the Gaussian reduction. -/
module
public import Search

public section
open Filter Topology
namespace Registration
noncomputable section
abbrev Stream := ℕ → Bool
def pad (n : ℕ) (x : Stream) : Stream := fun i => if i < n then x i else false
def prefixRank (s : Stream) : ℕ → ℕ
| 0 => 0
| n+1 => 2 * prefixRank s n + (s n).toNat
def precedes (x y : Stream) := ∀ n, prefixRank x n ≤ prefixRank y n

/-- A finite prefix score with a uniform error bound selects the least minimizer.
The stage tests also characterize all minimizing streams. -/
theorem selection (w : ℕ → ℕ) (hw : StrictMono w)
    (score : ℕ → Stream → ℝ) (F : Stream → ℝ)
    (err : ∀ q s, |score q (pad (w q) s) - F s| ≤ (1/2:ℝ)^(q+4) / 2) :
    let pass := fun q s => ∀ t, score q (pad (w q) s) ≤ score q (pad (w q) t) + 3*(1/2:ℝ)^(q+4)
    let best := fun s => ∀ t, F s ≤ F t
    let eligible := fun q x y => pad (w q) y = y ∧ pass q y ∧ precedes x y
    (∀ s, (∀ q, pass q s) ↔ best s) ∧
    ∃ seq : ℕ → Stream, seq 0 = (fun _ => false) ∧
      (∀ q, eligible q (seq q) (seq (q+1)) ∧
        ∀ u, eligible q (seq q) u → precedes (seq (q+1)) u) ∧
      ∃ a, Tendsto seq atTop (𝓝 a) ∧ best a ∧ ∀ r, best r → precedes a r := by
  intro pass best eligible
  have hr (s : Stream) (n : ℕ) : prefixRank s n = Wits.Search.rank s n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [prefixRank, Wits.Search.rank, ih]
  have he : precedes = Wits.Search.Before := by
    funext x y
    simp only [precedes, Wits.Search.Before, hr]
  unfold eligible
  rw [he]
  let d : Wits.Search.Data := ⟨w,hw,score,F,err⟩
  have hp (q s) : pass q s ↔ d.pass q s := by
    constructor
    · intro h
      exact h (d.min_score q).choose
    · intro h t
      exact le_trans h (add_le_add_left ((d.min_score q).choose_spec t) _)
  refine ⟨fun s => (forall_congr' fun q => hp q s).trans (d.all_tests s), d.seq, rfl, ?_, ?_⟩
  · intro q
    obtain ⟨⟨ht,hp',hb⟩,hm⟩ := d.rule q
    exact ⟨⟨ht,(hp _ _).mpr hp',hb⟩,fun u hu => hm u ⟨hu.1,(hp _ _).mp hu.2.1,hu.2.2⟩⟩
  · exact d.limit_least
end
end Registration
#print axioms Registration.selection

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitPoint

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}
variable {α : Type} {I : ι → Finset α} {F : ι → α → ℚ} {σ k : ℚ} {m₀ : ℕ → ℕ} {j : ι → ℤ}
variable {X : Env ι} {s r : ι → ℕ}
variable {l N : ι → ℕ} {v : ι → ℤ → ℚ} {u : ι → ℚ}
variable {M : ℕ → ℕ}

abbrev rad (X : Env ι) (M : ℕ → ℕ) := M ∘ X.stage
abbrev os (X : Env ι) (M : ℕ → ℕ) (σ : ℚ) := fun i => obsCount σ (X.stage i) (M (X.stage i))
abbrev st (X : Env ι) (M : ℕ → ℕ) := fun i => stateCount (M (X.stage i))
abbrev sz (X : Env ι) (M : ℕ → ℕ) := fun i => 100*M (X.stage i)^2
abbrev values (X : Env ι) (M : ℕ → ℕ) (σ : ℚ) := fun i =>
  entriesQ σ (X.stage i) (M (X.stage i)) (X.stream i)

theorem point_bound (hs : 0 < σ) (n : ℕ) (s : Bits) (x e : ℚ) :
    |pointQ σ n s x e| ≤ 2*|x|+2*(σ+1) := by
  have h : 0 ≤ cap σ x := by unfold cap;positivity
  unfold pointQ
  dsimp only
  apply (abs_add_le _ _).trans
  apply le_trans (b := cap σ x+|x|)
  swap
  · unfold cap; linarith
  rw [add_le_add_iff_right]
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem Setup.point_tab (h : Setup X M) (hs : 0 < σ) (hy : Fast X u)
    (hu : ∀ i, |u i| ≤ M (X.stage i)) :
    let Q := fun i => pointQ σ (100*M (X.stage i)^2) (X.stream i)
      (u i) (qPrecision σ (X.stage i) (M (X.stage i))/2)
    Fast X Q ∧ Small X.stage Q := by
  refine ⟨h.fast_point hs hy hu,?_⟩
  have hl := (Small.const 2).mul h.radius.2.small
  apply (hl.add (Small.const (2*(σ+1)))).bound
  intro i
  exact (point_bound hs (sz X M i) (X.stream i) (u i) (qPrecision σ (X.stage i) (rad X M i)/2)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hu i) (by norm_num : (0:ℚ) ≤ 2)) _)

theorem Setup.receiverAt (h : Setup X M) (hs : 0 < σ) (hn : FastN X n) :
    Tab X (rad X M) n (fun i j => pointQ σ (sz X M i) (X.stream i)
      (((j:ℚ)+1/2)/(n i+1)) (qPrecision σ (X.stage i) (rad X M i)/2)) := by
  let I := gridOf (rad X M) n
  have hy := Fast.mid (grid_input h.radius hn) (hn.lift I Int.cast)
  have hu : ∀ z : Inside I, |((z.1.2:ℚ)+1/2)/(n z.1.1+1)| ≤
      (rad X M z.1.1:ℚ) := fun z => (in_label z.2).2
  exact (h.lift I Int.cast).point_tab hs hy hu

theorem Setup.receiver (h : Setup X M) (hs : 0 < σ) :
    Tab X (rad X M) (os X M σ) (values X M σ) := by
  unfold values os entriesQ
  simpa only [values,entriesQ,sz,os,rad,Function.comp_apply] using h.receiverAt hs (h.obs hs)

theorem mass_abs {x y : ℚ} (he : x ≤ y) (n : ℕ) : |mass x y n| ≤ 2 := by
  have h := mass_correct he n
  have hi : 0 ≤ noise.real (Ico (x:ℝ) (y:ℝ)) := measureReal_nonneg
  have hj : noise.real (Ico (x:ℝ) (y:ℝ)) ≤ 1 := measureReal_le_one
  have hp : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2])

theorem risk_small (hm : Few q m) (hn : Few q n)
    (hv : Small (q ∘ parent (gridOf m n)) (fun z => v z.1.1 z.1.2)) (hu : Small q u) :
    Small q (fun i => price (m i) (n i) (v i) (u i) (tolerance (q i))) := by
  let J := fun i => precisionFor (labels (m i) (n i)) (difference (u i) (v i)) (tolerance (q i))
  let I := gridOf m n
  have h1 := hu.restrict (parent I)
  have hc := ((h1.sub hv).pow 2).sub (h1.pow 2)
  have hh : Small (q ∘ parent I) (fun z =>
      mass (wall 1 (u z.1.1) (n z.1.1) z.1.2) (wall 1 (u z.1.1) (n z.1.1) (z.1.2+1))
        (J z.1.1)) :=
    (Small.const 2).bound fun z => mass_abs (walls zero_lt_one _ _ _) _
  unfold price
  refine (hu.pow 2).add ?_
  exact Small.sum (I := I) (F := fun i j => mass (wall 1 (u i) (n i) j)
    (wall 1 (u i) (n i) (j+1)) (J i) * difference (u i) (v i) j) (grid_cost hm hn) (hh.mul hc)

end Wits.Gaussian.BitCost



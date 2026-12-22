/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CellChoice

@[expose] public section
/- L1063–1071. A common finite state table at every extension of the
   same square prefix. The estimates A and the actions use identical
   rational cells. The construction is before the singleton updates. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Cutoff
open Grid Search
set_option maxHeartbeats 880000

def stateRead (m n : ℕ) (v : ℤ → ℚ) (x : ℝ) := table m n v (8*x)
theorem state_finite {m n : ℕ} (hm : m ≤ n) (v : ℤ → ℚ) :
    RationalStep (stateRead m n v) := by
  let b := 8*n+7
  have hb : (b:ℝ)+1 = 8*((n:ℝ)+1) := by unfold b; push_cast; ring
  have hl (x : ℝ) : label b x = label n (8*x) := by
    unfold label; rw [hb];congr 1; ring
  let f := fun j => if j ∈ Finset.Ico (-(edge m n)) (edge m n) then v j else 0
  have he : stateRead m n v = fun x => if x = ((((m:ℚ)/8):ℚ):ℝ) then (v (edge m n - 1):ℝ)
      else readout b f x := by
    funext x
    push_cast
    by_cases h : x = (m:ℝ)/8
    · rw [if_pos h,stateRead,show 8*x = m by linarith]
      simp [table,cell]
    have hn : 8*x ≠ m := by intro hh;apply h;linarith
    rw [if_neg h,stateRead,table,cell,if_neg hn,readout,hl]
    by_cases ht : |8*x| ≤ m
    · have hj := (cell_test m n _).mpr ⟨(abs_le.mp ht).1,lt_of_le_of_ne (abs_le.mp ht).2 hn⟩
      have hx : |x| ≤ b := by
        rw [abs_mul,abs_of_pos (show (0:ℝ)<8 by norm_num)] at ht
        linarith [show (m:ℝ) ≤ n by exact_mod_cast hm,abs_nonneg x]
      simp only [if_pos ht,if_pos hx,f,if_pos hj]
    have hj : label n (8*x) ∉ Finset.Ico (-(edge m n)) (edge m n) := fun hh =>
      ht (abs_le.mpr ⟨((cell_test m n _).mp hh).1,((cell_test m n _).mp hh).2.le⟩)
    simp only [if_neg ht,f,if_neg hj,Rat.cast_zero,ite_self]
  rw [he]
  exact .update (.base _ _) _ _

theorem state_in {m n : ℕ} (v : ℤ → ℚ) {x : ℝ} (h : |x| ≤ (m:ℝ)/8) :
    stateRead m n v x = v (cell m n (8*x)) := by
  have ht : |8*x| ≤ m := by rw [abs_mul,abs_of_pos (show (0:ℝ)<8 by norm_num)];linarith
  rw [stateRead,table,if_pos ht]
theorem state_out {m n : ℕ} (v : ℤ → ℚ) {x : ℝ} (h : (m:ℝ)/8 < |x|) :
    stateRead m n v x = 0 := by
  have ht : ¬ |8*x| ≤ m := by rw [abs_mul,abs_of_pos (show (0:ℝ)<8 by norm_num)];linarith
  rw [stateRead,table,if_neg ht]
end Wits.Gaussian.Cutoff

namespace Wits.Gaussian.Parameters
open Search Grid Cutoff
set_option maxHeartbeats 1050000
variable (p : Parameters)
structure StateData (m : ℕ) (τ : ℝ) (r : Bits) (d A S : ℝ → ℝ) : Prop where
  finite : RationalStep S ∧ RationalStep A
  growth : ∀ x, |S x| ≤ 2*|x|+p.D+1/p.k
  small : ∀ x : ℝ, |x| ≤ (m:ℝ)/8 →
    |A x-row (p.k^2) (R d) x (S x)| ≤ 2*τ ∧
    |A x-p.family.leastRow (profile r) x| ≤ 5*τ ∧
    p.gap r x (S x) ≤ 9*τ
  outside : ∀ x : ℝ, (m:ℝ)/8 < |x| → S x = 0 ∧ A x = 0

theorem state_table {m n N : ℕ} {τ : ℝ} (hm : p.D ≤ (m:ℝ)/8)
    (hm' : 0 < m) (ht : 0 < τ) (ht' : 9*τ ≤ 1) (hn : p.modulus m * mesh n ≤ τ)
    (hn' : m ≤ n) (d : ℝ → ℝ) :
    ∃ a b : ℤ → ℚ, ∀ r, Observation p.σ m N τ r d →
      p.StateData m τ r d (stateRead m n a) (stateRead m n b) := by
  let c (j : ℤ) := (mid n j:ℝ)/8
  have hh (j : ℤ) := p.cell_choice (N := N) hm ht ht' hn d
    (show |(if |c j| ≤ (m:ℝ)/8 then c j else 0)| ≤ (m:ℝ)/8 by
      split
      · assumption
      rw [abs_zero]; positivity)
  choose a b hb hr using hh
  refine ⟨a,b,?_⟩
  intro r ho
  have inside (x : ℝ) (hx : |x| ≤ (m:ℝ)/8) :
      |stateRead m n a x-row (p.k^2) (R d) x (stateRead m n b x)| ≤ 2*τ ∧
      |stateRead m n a x-p.family.leastRow (profile r) x| ≤ 5*τ ∧
      p.gap r x (stateRead m n b x) ≤ 9*τ ∧ |stateRead m n b x| ≤ 2*|x|+p.D+1/p.k := by
    obtain ⟨h1,h2⟩ := small_cell hm' n hx
    rw [state_in _ hx,state_in _ hx]
    apply hr _ r ho x hx
    rw [if_pos (show |c (cell m n (8*x))| ≤ (m:ℝ)/8 from h1)]
    exact h2
  refine ⟨⟨state_finite hn' _,state_finite hn' _⟩,?_,?_,fun x hx => ⟨state_out _ hx,state_out _ hx⟩⟩
  · intro x
    rcases le_or_gt |x| ((m:ℝ)/8) with h|h
    · exact (inside _ h).2.2.2
    rw [state_out _ h,abs_zero]
    have hd : 0 < p.D := p.family.hd
    have := p.hk
    positivity
  intro x hx
  obtain ⟨h1,h2,h3,_⟩ := inside x hx
  exact ⟨h1,h2,h3⟩
end Wits.Gaussian.Parameters

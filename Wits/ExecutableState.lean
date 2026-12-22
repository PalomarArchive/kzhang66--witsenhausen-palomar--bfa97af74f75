/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RowSearch

@[expose] public section
/- Rational inputs for the row grid, with the real plant kept in the specification. -/
open Set
namespace Wits.Gaussian.Quad
open Search Grid Cutoff
set_option maxHeartbeats 1300000

theorem computed_state (p : Parameters) {k : ℚ} (hk : (k:ℝ) = p.k) {q m n l : ℕ}
    (hc : p.Checks q m) (hn : p.modulus m * mesh n ≤ Parameters.tau q)
    (hn' : m ≤ n) (v : ℤ → ℚ) {r : Bits}
    (ho : Observation p.σ m (Parameters.gridN m) (Parameters.tau q) r (table m l v)) :
    p.StateData m (Parameters.tau q) r (table m l v)
      (stateRead m n (estimate k q m l n v)) (stateRead m n (action k q m l n v)) := by
  let a := estimate k q m l n v
  let b := action k q m l n v
  obtain ⟨hm,_,hD,_⟩ := p.from_checks hc
  have inside (x : ℝ) (hx : |x| ≤ (m:ℝ)/8) :
      |stateRead m n a x-row (p.k^2) (R (table m l v)) x (stateRead m n b x)| ≤ 2*Parameters.tau q ∧
      |stateRead m n a x-p.family.leastRow (profile r) x| ≤ 5*Parameters.tau q ∧
      p.gap r x (stateRead m n b x) ≤ 9*Parameters.tau q ∧ |stateRead m n b x| ≤ 2*|x|+p.D+1/p.k := by
    obtain ⟨h1,h2⟩ := Parameters.small_cell hm n hx
    rw [state_in _ hx,state_in _ hx]
    let j := cell m n (8*x)
    obtain ⟨hb,hmin⟩ := chooseSignal_ok m n (costs k q m l n v j)
    exact p.accurate_choice hD (Parameters.tau_pos q) (Parameters.tau_bound q) hn
      (table m l v) h1 (costs k q m l n v j) (b j) hb (fun u _ => row_costs p hk q m l n v j u)
      hmin r ho x hx h2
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

def rationalRead (m n : ℕ) (v : ℤ → ℚ) (x : ℚ) : ℚ :=
  if |x| ≤ m then v (if x = m then edge m n-1 else ⌊x*((n:ℚ)+1)⌋) else 0

theorem read_ok (m n : ℕ) (v : ℤ → ℚ) (x : ℚ) :
    (rationalRead m n v x:ℝ) = table m n v x := by
  have h1 : |(x:ℝ)| ≤ m ↔ |x| ≤ m := by norm_cast
  have h2 : (x:ℝ) = m ↔ x = m := by norm_cast
  have h3 : label n x = ⌊x*((n:ℚ)+1)⌋ := by
    rw [label,← Rat.floor_cast (α := ℝ) (x*((n:ℚ)+1))]
    push_cast
    rfl
  simp only [rationalRead,table,cell,h1,h2,h3]
  split <;> simp

def rationalState (m n : ℕ) (v : ℤ → ℚ) (x : ℚ) := rationalRead m n v (8*x)

theorem state_ok (m n : ℕ) (v : ℤ → ℚ) (x : ℚ) :
    (rationalState m n v x:ℝ) = stateRead m n v x := by
  rw [rationalState,read_ok,stateRead]
  push_cast
  rfl
end Wits.Gaussian.Quad

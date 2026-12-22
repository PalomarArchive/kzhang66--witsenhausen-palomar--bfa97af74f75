/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13MeshChain

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}

def extendRow (c : Matrix) (row : ℕ → Entry) (j : ℕ) : Entry :=
  let v := fun i => (row i).1 + c i j
  let i := arg v j
  (v i,(i,j)::(row i).2)

def stored (N : ℕ) (row : ℕ → Entry) : List Entry :=
  (List.range (N+1)).map row

def fetch (L : List Entry) (i : ℕ) : Entry := L[i]?.getD (0,[])

theorem fetch_stored (row : ℕ → Entry) (h : i ≤ N) :
    fetch (stored N row) i = row i := by
  have h' : i < (List.range (N+1)).length := by simpa using Nat.lt_succ_of_le h
  simp [fetch,stored,List.getElem?_eq_getElem h']

/-- The first row eliminates the unreachable zero-stage states. -/
def rows (c : Matrix) (N : ℕ) : ℕ → List Entry
  | 0 => stored N (fun j => (c 0 j,[(0,j)]))
  | s+1 => stored N (extendRow c (fetch (rows c N s)))

def optimal (c : Matrix) (s j : ℕ) (z : Entry) : Prop :=
  Chain s j z.2 ∧ z.1 = total c z.2 ∧ ∀ R, Chain s j R → z.1 ≤ total c R

theorem advance (c : Matrix) (row : ℕ → Entry) (h : ∀ i ≤ j, optimal c s i (row i)) :
    optimal c (s+1) j (extendRow c row j) := by
  let v := fun i => (row i).1 + c i j
  let i := arg v j
  have hi : i ≤ j := (arg_spec v j).1
  obtain ⟨hr,he,_⟩ := h i hi
  change optimal c (s+1) j (v i,(i,j)::(row i).2)
  refine ⟨.add hr hi,?_,?_⟩
  · change (row i).1 + c i j = total c ((i,j)::(row i).2)
    rw [he,total_step,add_comm]
  intro R hr'
  cases hr' with
  | @add _ k _ Q hq hkj =>
    apply ((arg_spec v j).2 k hkj).trans
    rw [total_step,add_comm]
    exact add_le_add ((h k hkj).2.2 Q hq) le_rfl

theorem recursion (c : Matrix) (s : ℕ) (hj : j ≤ N) :
    optimal c (s+1) j (fetch (rows c N s) j) := by
  induction s generalizing j with
  | zero =>
    rw [rows,fetch_stored _ hj]
    refine ⟨.add .start (Nat.zero_le _),by simp [total],fun R h => ?_⟩
    rw [first_edge h]
    simp [total]
  | succ s ih =>
    rw [rows,fetch_stored _ hj]
    exact advance _ _ (fun i hi => ih (hi.trans hj))

def solve (c : Matrix) (N s : ℕ) := fetch (rows c N s) N

theorem backtrack (c : Matrix) (N s : ℕ) :
    optimal c (s+1) N (solve c N s) := recursion c s le_rfl

end Wits.Gaussian.V13.Design.Mesh

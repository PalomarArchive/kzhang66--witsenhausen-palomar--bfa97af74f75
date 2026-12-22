/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PolynomialMesh
public import Wits.RationalGrid

@[expose] public section
/- A concrete rational partition for Appendix C: J=m(n+1) on the
   positive side. Labels -J,...,J-1 index the 2J equal cells. The
   value at the closed right endpoint is taken from the final cell. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Cutoff
open Grid Search
set_option maxHeartbeats 950000
def edge (m n : ℕ) : ℤ := m*((n:ℤ)+1)
def mid (n : ℕ) (j : ℤ) : ℚ := ((j:ℚ)+1/2)/(n+1)
def cell (m n : ℕ) (y : ℝ) := if y = m then edge m n - 1 else label n y
def table (m n : ℕ) (v : ℤ → ℚ) (y : ℝ) : ℝ :=
  if |y| ≤ m then (v (cell m n y):ℝ) else 0

theorem edge_cast (m n : ℕ) : (edge m n:ℝ) = (m:ℝ)*(n+1) := by simp [edge]
theorem cell_test (m n : ℕ) (y : ℝ) :
    label n y ∈ Finset.Ico (-(edge m n)) (edge m n) ↔ -(m:ℝ) ≤ y ∧ y < m := by
  rw [Finset.mem_Ico,label,Int.le_floor,Int.floor_lt,Int.cast_neg,edge_cast,← neg_mul]
  have hp : 0 < (n:ℝ)+1 := by positivity
  rw [mul_le_mul_iff_of_pos_right hp,mul_lt_mul_iff_of_pos_right hp]

theorem tab_finite {m n : ℕ} (hm : m ≤ n) (v : ℤ → ℚ) : RationalStep (table m n v) := by
  let f := fun j => if j ∈ Finset.Ico (-(edge m n)) (edge m n) then v j else 0
  have he : table m n v = fun y => if y = ((m:ℚ):ℝ) then (v (edge m n - 1):ℝ)
      else readout n f y := by
    funext y
    push_cast
    by_cases h : y = m
    · subst y; simp [table,cell]
    rw [if_neg h,table,cell,if_neg h,readout]
    by_cases ht : |y| ≤ m
    · have hj := (cell_test m n y).mpr ⟨(abs_le.mp ht).1,lt_of_le_of_ne (abs_le.mp ht).2 h⟩
      simp only [if_pos ht,if_pos (ht.trans (Nat.cast_le.mpr hm)),f,if_pos hj]
    have hj : label n y ∉ Finset.Ico (-(edge m n)) (edge m n) := fun hh =>
      ht (abs_le.mpr ⟨((cell_test m n y).mp hh).1,((cell_test m n y).mp hh).2.le⟩)
    simp only [if_neg ht,f,if_neg hj,Rat.cast_zero,ite_self]
  rw [he]
  exact .update (.base _ _) _ _

theorem mid_correct {m n : ℕ} (hm : 0 < m) {y : ℝ} (hy : |y| ≤ m) :
    |(mid n (cell m n y):ℝ)| ≤ m ∧ |(mid n (cell m n y):ℝ)-y| ≤ mesh n / 2 := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hJ : 0 < edge m n := by unfold edge;positivity
  have hs : cell m n y ∈ Finset.Ico (-(edge m n)) (edge m n) := by
    rw [cell]
    split
    · rw [Finset.mem_Ico];omega
    · rename_i h
      exact (cell_test _ _ _).mpr ⟨(abs_le.mp hy).1,lt_of_le_of_ne (abs_le.mp hy).2 h⟩
  have hlo : (-(edge m n):ℝ) ≤ (cell m n y:ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hs).1
  have hhi : (cell m n y:ℝ)+1 ≤ (edge m n:ℝ) := by
    exact_mod_cast Int.add_one_le_of_lt (Finset.mem_Ico.mp hs).2
  rw [edge_cast] at hlo hhi
  have hpos : (cell m n y:ℝ) ≤ y*((n:ℝ)+1) ∧ y*((n:ℝ)+1) ≤ (cell m n y:ℝ)+1 := by
    unfold cell label
    split
    · rename_i h
      subst y
      push_cast
      rw [edge_cast]
      constructor <;> linarith
    exact ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  unfold mid mesh
  push_cast
  constructor
  · rw [abs_le,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith
  rw [abs_le]
  have he : 1/((n:ℝ)+1)/2*((n:ℝ)+1) = 1/2 := by rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hp.ne']
  constructor <;> apply le_of_mul_le_mul_right _ hp <;>
    simp only [sub_mul,div_mul_cancel₀ _ hp.ne',neg_mul,he] <;> linarith [hpos.1,hpos.2]

def entries (σ : ℝ) (N n b : ℕ) (r : Bits) (i : ℤ) :=
  down b (approx σ N r (mid n i))
def receiver (σ : ℝ) (N m n b : ℕ) (r : Bits) := table m n (entries σ N n b r)
theorem receiver_prefix {σ : ℝ} {N : ℕ} {r s : Bits} (h : rank r (2*N^2) = rank s (2*N^2))
    (m n b : ℕ) : receiver σ N m n b r = receiver σ N m n b s := by
  unfold receiver entries
  rw [fixed_prefix h]

theorem table_uniform {m N n b : ℕ} {σ ξ : ℝ} (hs : 0 < σ) (hm : 0 < m)
    (hN : 100*m^2 ≤ N) (hc : radius σ m N ≤ ξ)
    (hn : meshL σ m N * mesh n ≤ ξ) (hb : mesh b ≤ ξ/2)
    (r : Bits) {y : ℝ} (hy : |y| ≤ m) :
    |receiver σ N m n b r y - trial σ (profile r) y| ≤ 2*ξ := by
  let z := (mid n (cell m n y):ℝ)
  obtain ⟨hz,hz'⟩ := mid_correct (n := n) hm hy
  have hc1 := (uniform_receiver hm hN hs r hy).trans hc
  have hL : 0 ≤ meshL σ m N := by
    have := scale_pos σ
    have := floor_pos σ m
    unfold meshL B
    positivity
  have h2 : |approx σ N r z-approx σ N r y| ≤ ξ/2 := by
    apply (approx_lip hm hs N r hz hy).trans
    exact (mul_le_mul_of_nonneg_left hz' hL).trans (by linarith)
  rw [receiver,table,if_pos hy,entries]
  apply (abs_sub_le _ (approx σ N r z) _).trans
  have h1 := (down_error b (approx σ N r z)).trans hb
  have h3 := (abs_sub_le _ (approx σ N r y) _).trans (add_le_add h2 hc1)
  exact (add_le_add h1 h3).trans (by linarith)

theorem mesh_exists (m N : ℕ) (σ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ n b, m ≤ n ∧ meshL σ m N * mesh n ≤ ξ ∧ mesh b ≤ ξ/2 := by
  have hh := mesh_zero.const_mul (meshL σ m N)
  rw [mul_zero] at hh
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop m).and (hh.eventually (ge_mem_nhds hξ))).exists
  obtain ⟨b,hb⟩ := (mesh_zero.eventually (ge_mem_nhds (half_pos hξ))).exists
  exact ⟨n,b,hn,hn',hb⟩
end Wits.Gaussian.Cutoff

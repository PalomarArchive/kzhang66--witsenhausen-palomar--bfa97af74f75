/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PinRow

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {E : Set ℝ} (H : Branch p a b) {M : Mesh a b n}

def ends (M : Mesh a b n) := M.cell 0 ∪ M.cell (n-1)
theorem ends_sub (M : Mesh a b n) : ends M ⊆ Icc a b :=
  union_subset (M.subset M.hn) (M.subset (by have := M.hn;omega))
theorem ends_meas (M : Mesh a b n) : MeasurableSet (ends M) :=
  measurableSet_Icc.union measurableSet_Icc
theorem ends_measure (hw : ∀ i < n, M.width i ≤ B) : volume.real (ends M) ≤ 2*B := by
  have h := M.hn
  have h' : n-1 < n := by omega
  have hh : volume.real (ends M) ≤ volume.real (M.cell 0) + volume.real (M.cell (n-1)) :=
    measureReal_union_le _ _
  have hm (i) (hi : i < n) : volume.real (M.cell i) = M.width i := by
    rw [Mesh.cell,Real.volume_real_Icc_of_le (M.inc _ hi).le];rfl
  rw [hm _ h,hm _ h'] at hh
  rw [two_mul]
  exact hh.trans (add_le_add (hw _ h) (hw _ h'))

theorem line_pins (he : E ⊆ {a,b}) (M : Mesh a b n) (f : ℝ → ℝ) (hx : x ∈ E) :
    M.line (E.indicator f) x = f x := by
  apply Eq.trans _ (indicator_of_mem hx _)
  rcases he hx with h|h
  · rw [show x = M.edge 0 from Eq.trans h M.left.symm]
    exact M.line_node _ (Nat.zero_le _)
  rw [show x = M.edge n from Eq.trans h M.right.symm]
  exact M.line_node _ le_rfl
theorem line_bounded (hb : 0 ≤ B) (hf : ∀ x ∈ Icc a b, |f x| ≤ B)
    (hx : x ∈ Icc a b) (E : Set ℝ) (M : Mesh a b n) :
    |M.line (E.indicator f) x| ≤ B := by
  have hh (i) (hi : i ≤ n) : |E.indicator f (M.edge i)| ≤ B := by
    by_cases h : M.edge i ∈ E
    · simpa only [indicator_of_mem h] using hf _ (M.node hi)
    simp [h,hb]
  obtain ⟨i,hi,hy⟩ := M.cover hx
  obtain ⟨t,ht,rfl⟩ := M.coordinate hi hy
  rw [M.line_cell _ hi ht,blend]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  linarith only [mul_le_mul_of_nonneg_left (hh _ hi.le) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (hh _ hi) ht.1]

theorem line_vanish (he : E ⊆ {a,b}) (hx : x ∈ Icc a b)
    (h : x ∉ ends M) (f : ℝ → ℝ) : M.line (E.indicator f) x = 0 := by
  obtain ⟨i,hi,hy⟩ := M.cover hx
  have h0 : 0 < i := Nat.pos_of_ne_zero (fun e => h (Or.inl (e ▸ hy)))
  have hn : i+1 < n := lt_of_le_of_ne hi (fun e => h
    (Or.inr (by rwa [show n-1 = i by omega])))
  have hh (j) (hj : 0 < j) (hj' : j < n) : M.edge j ∉ E := by
    have hl := M.left.ge.trans_lt ((M.inc _ M.hn).trans_le (M.ordered hj hj'.le))
    have hr := (M.inc j hj').trans_le (M.node hj').2
    intro hu
    rcases he hu with h'|h'
    · exact hl.ne' h'
    exact hr.ne h'
  obtain ⟨t,ht,rfl⟩ := M.coordinate hi hy
  rw [M.line_cell _ hi ht,indicator_of_notMem (hh i h0 hi),
    indicator_of_notMem (hh (i+1) (by omega) hn)]
  simp [blend]
end Branch

end Wits.Gaussian.Spline

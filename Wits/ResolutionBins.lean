/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionCDF
public import Wits.BoxActual

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

variable {N i j : ℕ} {x y : ℝ}
def before (N i : ℕ) := {x : ℝ | (N:ℝ)*F x < i}
def cell (N i : ℕ) := before N (i+1) \ before N i
def rank (N : ℕ) (x : ℝ) := ⌊(N:ℝ)*F x⌋₊
theorem cont_F : Continuous F := continuous_iff_continuousAt.mpr fun x => (F_deriv x).continuousAt
theorem measurable_before (N i : ℕ) : MeasurableSet (before N i) :=
  measurableSet_lt (measurable_const.mul cont_F.measurable) measurable_const
theorem cell_meas (N i : ℕ) : MeasurableSet (cell N i) :=
  (measurable_before N _).diff (measurable_before N _)
theorem rank_lt (hN : 0 < N) (x : ℝ) : rank N x < N := by
  have hn := (F_range x).1
  rw [rank,Nat.floor_lt (by positivity)]
  exact mul_lt_of_lt_one_right (by positivity) (F_range x).2
theorem in_cell : x ∈ cell N i ↔ rank N x = i := by
  have hn := (F_range x).1
  rw [rank,Nat.floor_eq_iff (by positivity)]
  simp [cell,before,and_comm]
theorem ranked (N : ℕ) : Monotone (rank N) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left (F_strict.monotone h) (by positivity))
theorem earlier (hx : x ∈ cell N i) (hy : y ∈ cell N j) (hij : i < j) : x < y :=
  lt_of_not_ge fun he => not_le.mpr hij (by
    simpa only [in_cell.mp hx,in_cell.mp hy] using ranked N he)
theorem nested_before (N i : ℕ) : before N i ⊆ before N (i+1) :=
  fun x h => lt_trans (show (N:ℝ)*F x < i from h) (show (i:ℝ) < (↑(i+1:ℕ):ℝ) by exact_mod_cast Nat.lt_succ_self i)
theorem before_shape (hN : 0 < N) (hi : i ≤ N) :
    (i = 0 ∧ before N i = ∅) ∨ (i = N ∧ before N i = univ) ∨
    ∃ y, before N i = Iio y ∧ F y = i/(N:ℝ) := by
  have hn : 0 < (N:ℝ) := by positivity
  by_cases h : i = 0
  · subst i
    left
    refine ⟨rfl,Set.eq_empty_of_forall_notMem ?_⟩
    intro x hx
    exact (not_lt.mpr (mul_nonneg hn.le (F_range x).1.le)) (by simpa [before] using hx)
  right
  rcases hi.eq_or_lt with h'|h'
  · subst i
    exact .inl ⟨rfl,eq_univ_of_forall fun x => mul_lt_of_lt_one_right hn (F_range x).2⟩
  obtain ⟨y,hy⟩ := F_surj (show (0:ℝ) < i/(N:ℝ) by positivity)
    ((div_lt_iff₀ hn).mpr (by rw [one_mul];exact_mod_cast h'))
  right
  refine ⟨y,?_,hy⟩
  ext x
  rw [mem_Iio,← F_strict.lt_iff_lt,hy,lt_div_iff₀ hn,mul_comm]
  rfl
theorem before_mass (hN : 0 < N) (hi : i ≤ N) :
    noise.real (before N i) = i/(N:ℝ) := by
  rcases before_shape hN hi with ⟨rfl,he⟩|⟨rfl,he⟩|⟨y,he,hf⟩
  · simp [he]
  · rw [he,probReal_univ,div_self (by positivity)]
  rw [he,← hf,← compl_Ici,measureReal_compl measurableSet_Ici,probReal_univ];rfl
theorem split_before (N i : ℕ) : Disjoint (before N i) (cell N i) ∧
    before N i ∪ cell N i = before N (i+1) :=
  ⟨disjoint_sdiff_right,union_diff_cancel (nested_before N i)⟩
theorem cell_mass (hi : i < N) : noise.real (cell N i) = 1/(N:ℝ) := by
  have hn : 0 < N := Nat.zero_lt_of_lt hi
  have h := measureReal_union (μ := noise) (split_before N i).1 (cell_meas N i)
  rw [(split_before N i).2,before_mass hn hi,before_mass hn hi.le,Nat.cast_succ] at h
  rw [add_div] at h
  linarith
theorem cell_sum (hN : 0 < N) {f : ℝ → ℝ} (hf : Integrable f noise) :
    (∫ x, f x ∂noise) = ∑ i ∈ Finset.range N, ∫ x in cell N i, f x ∂noise := by
  have hi (i : ℕ) (_ : i ∈ Finset.range N) := hf.indicator (cell_meas N i)
  simp_rw [← integral_indicator (cell_meas N _)]
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [Finset.sum_eq_single_of_mem (rank N x) (Finset.mem_range.mpr (rank_lt hN x)),
    indicator_of_mem (in_cell.mpr rfl)]
  exact fun _ _ h => indicator_of_notMem (mt in_cell.mp (Ne.symm h)) _

end Wits.Gaussian.Resolution

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ActionMetric

@[expose] public section
/- Section 4. Finite rational tables. At resolution n the grid is cut off
   at ±n. Only integer labels between the two endpoint labels are read.
   A finite sequence of singleton overrides is allowed. -/
open MeasureTheory Filter Set Topology
noncomputable section
namespace Wits.Grid
set_option maxHeartbeats 850000

def label (n : ℕ) (x : ℝ) := ⌊x*((n:ℝ)+1)⌋
def node (n : ℕ) (i : ℤ) : ℚ := i/((n:ℚ)+1)
def down (n : ℕ) (x : ℝ) := node n (label n x)
def readout (n : ℕ) (a : ℤ → ℚ) (x : ℝ) : ℝ :=
  if |x| ≤ n then (a (label n x) : ℝ) else 0
inductive RationalStep : (ℝ → ℝ) → Prop where
  | base (n : ℕ) (a : ℤ → ℚ) : RationalStep (readout n a)
  | update {f : ℝ → ℝ} (h : RationalStep f) (x y : ℚ) :
      RationalStep (fun t => if t = x then (y:ℝ) else f t)

theorem label_mono (n : ℕ) : Monotone (label n) :=
  fun _ _ h => Int.floor_mono (mul_le_mul_of_nonneg_right h (by positivity))

theorem labels_finite (n : ℕ) :
    (label n '' Icc (-(n:ℝ)) n).Finite :=
  (Set.finite_Icc (label n (-n)) (label n n)).subset (by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨label_mono n hx.1,label_mono n hx.2⟩)

theorem readout_ext (n : ℕ) {a b : ℤ → ℚ}
    (hab : ∀ j ∈ label n '' Icc (-(n:ℝ)) n, a j = b j) :
    readout n a = readout n b := by
  ext x
  by_cases h : |x| ≤ n
  · simp [readout,h,hab _ (mem_image_of_mem _ (abs_le.mp h))]
  simp [readout,h]

theorem RationalStep.meas {f} (hf : RationalStep f) : Measurable f := by
  induction hf with
  | base n a =>
    have h := (measurable_of_countable (fun i => (a i : ℝ))).comp (label_mono n).measurable
    exact Measurable.ite (measurableSet_le (continuous_id.abs.measurable) measurable_const) h measurable_const
  | update _ x y ih => exact Measurable.ite (measurableSet_singleton _) measurable_const ih

theorem RationalStep.rat {f} (hf : RationalStep f) (x : ℝ) : ∃ v : ℚ, f x = v := by
  induction hf with
  | base n a =>
    rw [readout]
    split
    · exact ⟨_,rfl⟩
    exact ⟨0,by simp⟩
  | update _ x y ih =>
    dsimp
    split
    · exact ⟨y,rfl⟩
    exact ih

theorem RationalStep.finite {f} (hf : RationalStep f) : (range f).Finite := by
  induction hf with
  | base n a =>
    refine (((labels_finite n).image (fun i => (a i : ℝ))).insert 0).subset ?_
    rintro _ ⟨x,rfl⟩
    unfold readout
    split
    · rename_i hx
      exact Or.inr ⟨_,mem_image_of_mem _ (abs_le.mp hx),rfl⟩
    exact Or.inl rfl
  | update _ x y ih =>
    refine (ih.insert (y:ℝ)).subset ?_
    rintro _ ⟨v,rfl⟩
    dsimp
    split
    · exact Or.inl rfl
    exact Or.inr (mem_range_self v)

def mesh (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem mesh_zero : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
theorem down_error (n : ℕ) (x : ℝ) : |(down n x:ℝ)-x| ≤ mesh n := by
  unfold down node label mesh
  push_cast
  have hp : (0:ℝ) < n+1 := by positivity
  rw [abs_sub_comm]
  have de (v : ℝ) : x - v/((n:ℝ)+1) = (x*((n:ℝ)+1)-v)/((n:ℝ)+1) := by
    rw [sub_div,mul_div_cancel_right₀ _ hp.ne']
  rw [de,abs_div,abs_of_pos hp]
  gcongr
  exact abs_le.mpr ⟨by linarith [Int.floor_le (x*((n:ℝ)+1))],
    by linarith [Int.lt_floor_add_one (x*((n:ℝ)+1))]⟩

theorem round_bd (n : ℕ) (x : ℝ) : |(down n x:ℝ)| ≤ |x|+1 := by
  have h : mesh n ≤ 1 := by unfold mesh; exact div_le_self (by norm_num) (by simp)
  linarith [abs_sub_abs_le_abs_sub (down n x:ℝ) x,down_error n x]

theorem down_limit {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {v : ℕ → ℝ} {x : ℝ}
    (h : Tendsto v atTop (𝓝 x)) : Tendsto (fun i => (down (k i) (v i):ℝ)) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(mesh_zero.comp hk).eventually (gt_mem_nhds (half_pos he)),
    Metric.tendsto_nhds.mp h _ (half_pos he)] with i hi hv
  apply lt_of_le_of_lt (dist_triangle _ (v i) _)
  rw [Real.dist_eq]
  change mesh (k i) < ε/2 at hi
  linarith [down_error (k i) (v i)]

def sample (n : ℕ) (u : ℝ → ℝ) := readout n (fun j => down n (u (node n j)))
theorem sample_table (n : ℕ) (u : ℝ → ℝ) : RationalStep (sample n u) := .base _ _

theorem sample_at {n : ℕ} {x : ℝ} (hx : |x| ≤ n) (u : ℝ → ℝ) :
    sample n u x = (down n (u (down n x)):ℝ) := if_pos hx

theorem sample_growth (n : ℕ) {u : ℝ → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ x, |u x| ≤ 2*|x|+B) (x : ℝ) : |sample n u x| ≤ 2*|x|+B+3 := by
  by_cases h : |x| ≤ n
  · rw [sample_at h]
    linarith [round_bd n (u (down n x)),hu (down n x),round_bd n x]
  simp only [sample,readout,if_neg h,abs_zero]
  positivity

def write (t : ℕ → ℝ) (v : ℕ → ℚ) (u : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => u
  | n+1 => fun x => if x = t n then (v n:ℝ) else write t v u n x

theorem write_table {t : ℕ → ℝ} (ht : ∀ i, ∃ y : ℚ, t i = y)
    (v : ℕ → ℚ) {u} (hu : RationalStep u) (n : ℕ) : RationalStep (write t v u n) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    obtain ⟨y,hy⟩ := ht n
    rw [write,hy]
    exact .update ih y (v n)

theorem write_eq {t : ℕ → ℝ} (ht : Function.Injective t) (v : ℕ → ℚ) (u : ℝ → ℝ)
    {j n : ℕ} (hj : j < n) : write t v u n (t j) = v j := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [write]
    split
    · rename_i h
      rw [ht h]
    rename_i h
    exact ih (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun he => h (congrArg t he)))

theorem write_out (t : ℕ → ℝ) (v : ℕ → ℚ) (u : ℝ → ℝ)
    {n : ℕ} {x : ℝ} (h : ∀ j < n, x ≠ t j) : write t v u n x = u x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [write,if_neg (h n (by omega))]
    exact ih (fun j hj => h j (by omega))

theorem write_growth {t : ℕ → ℝ} {v : ℕ → ℚ} {u : ℝ → ℝ}
    {B : ℝ} (hu : ∀ x, |u x| ≤ 2*|x|+B) (hv : ∀ i, |(v i:ℝ)| ≤ 2*|t i|+B)
    (n : ℕ) (x : ℝ) : |write t v u n x| ≤ 2*|x|+B := by
  induction n with
  | zero => exact hu x
  | succ n ih =>
    simp only [write]
    split
    · rename_i h
      rw [h]
      exact hv _
    exact ih
end Wits.Grid

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Search

@[expose] public section
/- Finite rational part of the selection rule. Inputs are a width and
   a rational score for each finite vector, separately at each stage.
   All functions through "run" are executable. -/
namespace Wits.Search.Machine
set_option maxHeartbeats 600000
abbrev Word (n : ℕ) := Fin n → Bool
def bits {n : ℕ} (v : Word n) : Bits := fun i => if hi : i < n then v ⟨i,hi⟩ else false
def take (n : ℕ) (s : Bits) : Word n := fun i => s i
def words (n : ℕ) : Finset (Word n) := Finset.univ
def delta (q : ℕ) := (1/2:ℚ)^(q+4)
def minScore {n : ℕ} (f : Word n → ℚ) : ℚ := ((words n).image f).min' (by simp [words])
def survivors {n : ℕ} (q : ℕ) (f : Word n → ℚ) : Finset (Word n) :=
  let z := minScore f
  (words n).filter (fun v => f v ≤ z + 3*delta q)
def eligible {n : ℕ} (q : ℕ) (f : Word n → ℚ) (old : Bits) : Finset (Word n) :=
  let t := rank old n
  (survivors q f).filter (fun v => t ≤ rank (bits v) n)
def numbers {n : ℕ} (q : ℕ) (f : Word n → ℚ) (old : Bits) :=
  (eligible q f old).image (fun v => rank (bits v) n)
def readRank (n t : ℕ) : Bits :=
  fun i => decide (∃ v ∈ words n, rank (bits v) n = t ∧ bits v i = true)
def step {n : ℕ} (q : ℕ) (f : Word n → ℚ) (old : Bits) : Bits :=
  let s := numbers q f old
  if h : s.Nonempty then readRank n (s.min' h) else fun _ => false
def lower {n : ℕ} (q : ℕ) (f : Word n → ℚ) := minScore f - delta q/2
def upper {n : ℕ} (q : ℕ) (f : Word n → ℚ) := minScore f + 7*delta q/2
def run {width : ℕ → ℕ} (f : (q : ℕ) → Word (width q) → ℚ) : ℕ → Bits
  | 0 => fun _ => false
  | q+1 => step q (f q) (run f q)

theorem bits_take (n : ℕ) (s : Bits) : bits (take n s) = trunc n s := by
  funext i
  by_cases h : i < n <;> simp [bits,take,trunc,h]
theorem trunc_bits {n : ℕ} (v : Word n) : trunc n (bits v) = bits v := by
  funext i
  by_cases h : i < n <;> simp [bits,trunc,h]
theorem total_words (n : ℕ) : (words n).card = 2^n := by simp [words,Word]
theorem readRank_exact {n : ℕ} (v : Word n) :
    readRank n (rank (bits v) n) = bits v := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [readRank,decide_eq_true_eq]
  constructor
  · rintro ⟨w,_,h,hw⟩
    have he := trunc_eq h
    rw [trunc_bits,trunc_bits] at he
    rwa [he] at hw
  intro h
  exact ⟨v,Finset.mem_univ _,rfl,h⟩

variable (d : Data) (q : ℕ) (f : Word (d.width q) → ℚ)
def Scores := ∀ v, (f v:ℝ) = d.score q (bits v)
theorem delta_eq : (delta q:ℝ) = η q := by simp [delta,η]

variable {d q f}
theorem z_eq (hs : Scores d q f) : (minScore f:ℝ) = d.z q := by
  apply le_antisymm
  · let r := (d.min_score q).choose
    have h : minScore f ≤ f (take _ r) :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have h' := Rat.cast_le (K := ℝ) |>.mpr h
    rw [hs,bits_take] at h'
    exact h'
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp (show minScore f ∈ (words _).image f from
    Finset.min'_mem _ _)
  rw [← hv,hs,← trunc_bits v]
  exact (d.min_score q).choose_spec (bits v)

theorem survives_iff (hs : Scores d q f) (v : Word (d.width q)) :
    v ∈ survivors q f ↔ d.pass q (bits v) := by
  simp only [survivors,Finset.mem_filter,words,Finset.mem_univ,true_and]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rw [hs,z_eq hs,delta_eq,Data.pass,Data.scoreAt,trunc_bits]

theorem accepted_iff (hs : Scores d q f) {old : Bits} (hr : d.Ready q old)
    (v : Word (d.width q)) :
    v ∈ eligible q f old ↔ d.Eligible q old (bits v) := by
  simp only [eligible,Finset.mem_filter,survives_iff hs,Data.Eligible,trunc_bits,true_and]
  exact and_congr_right fun _ => ⟨before_of_rank hr.1,fun h => h _⟩

theorem mem_numbers (hs : Scores d q f) {old s : Bits} (hr : d.Ready q old)
    (he : d.Eligible q old s) : rank s (d.width q) ∈ numbers q f old := by
  apply Finset.mem_image.mpr
  refine ⟨take _ s,(accepted_iff hs hr _).mpr ?_,?_⟩ <;> rw [bits_take,he.1]
  exact he

theorem valid_step (hs : Scores d q f) {old : Bits} (hr : d.Ready q old) :
    (numbers q f old).Nonempty ∧ d.Pick q old (step q f old) := by
  obtain ⟨s,he,_⟩ := d.pick_exists hr
  have hn : (numbers q f old).Nonempty := ⟨_,mem_numbers hs hr he⟩
  refine ⟨hn,?_⟩
  simp only [step,dif_pos hn]
  obtain ⟨v,hv,hmin⟩ := Finset.mem_image.mp ((numbers q f old).min'_mem hn)
  rw [← hmin,readRank_exact]
  refine ⟨(accepted_iff hs hr v).mp hv,?_⟩
  intro t ht
  apply before_of_rank (trunc_bits v)
  rw [hmin]
  exact Finset.min'_le _ _ (mem_numbers hs hr ht)

theorem identical_selection {F : (q : ℕ) → Word (d.width q) → ℚ}
    (hs : ∀ q, Scores d q (F q)) (i : ℕ) : run F i = d.seq i := by
  induction i with
  | zero => rfl
  | succ q ih =>
    rw [run,ih]
    have h := (valid_step (hs q) (d.run q).property).2
    exact before_unique (h.2 _ (d.rule q).1) ((d.rule q).2 _ h.1)
end Wits.Search.Machine

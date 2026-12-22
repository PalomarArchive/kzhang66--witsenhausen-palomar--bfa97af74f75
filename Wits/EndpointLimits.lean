/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GridResults

@[expose] public section
/- Section 4, Corollary 4.6. A finite pair of extrema, with a vanishing
   outward margin, followed by intersections of the first n intervals.
   Each extremum may approach a different optimizer. -/
open Set Filter Topology
noncomputable section
namespace Wits.Intervals
set_option maxHeartbeats 900000
variable {A : Set ℝ}

def lower (a : ℕ → ℚ) : ℕ → ℚ
  | 0 => a 0
  | i+1 => max (lower a i) (a (i+1))
def upper (b : ℕ → ℚ) : ℕ → ℚ
  | 0 => b 0
  | i+1 => min (upper b i) (b (i+1))

theorem lower_step (a : ℕ → ℚ) : Monotone (lower a) ∧ ∀ n, a n ≤ lower a n := by
  constructor
  · exact monotone_nat_of_le_succ (fun i => by rw [lower]; exact le_max_left _ _)
  intro n
  cases n <;> simp [lower]

theorem upper_step (b : ℕ → ℚ) : Antitone (upper b) ∧ ∀ n, upper b n ≤ b n := by
  constructor
  · exact antitone_nat_of_succ_le (fun i => by rw [upper]; exact min_le_left _ _)
  intro n
  cases n <;> simp [upper]

def Nested (A : Set ℝ) (l u : ℕ → ℚ) :=
    Monotone l ∧ Antitone u ∧
    (∀ i, (l i:ℝ) ≤ sInf A ∧ sInf A ≤ sSup A ∧ sSup A ≤ (u i:ℝ)) ∧
    Tendsto (fun i => (l i:ℝ)) atTop (𝓝 (sInf A)) ∧
    Tendsto (fun i => (u i:ℝ)) atTop (𝓝 (sSup A))

def Cluster (A : Set ℝ) {ι : Type} (I : ℕ → Set ι) (f : ℕ → ι → ℝ) :=
  ∀ (k : ℕ → ℕ) (s : ℕ → ι), StrictMono k → (∀ n, s n ∈ I (k n)) →
    ∃ a ∈ A, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => f (k (φ n)) (s (φ n))) atTop (𝓝 a)

theorem smaller {ι : Type} {I : ℕ → Set ι} {f : ℕ → ι → ℝ} (hf : Cluster A I f)
    {b : ℝ} (hb : b < sInf A) (hl : BddBelow A) :
    ∀ᶠ n in atTop, ∀ s ∈ I n, b < f n s := by
  by_contra h
  obtain ⟨k,hk,hw⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  push_neg at hw
  choose s hs hs' using hw
  obtain ⟨a,ha,φ,_,ht⟩ := hf k s hk hs
  have huu : a ≤ b := le_of_tendsto ht (.of_forall fun _ => hs' _)
  exact not_lt_of_ge huu (hb.trans_le (csInf_le hl ha))

theorem larger {ι : Type} {I : ℕ → Set ι} {g : ℕ → ι → ℝ} (hg : Cluster A I g)
    {b : ℝ} (hb : sSup A < b) (hu : BddAbove A) :
    ∀ᶠ n in atTop, ∀ s ∈ I n, g n s < b := by
  by_contra h
  obtain ⟨k,hk,hw⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  push_neg at hw
  choose s hs hs' using hw
  obtain ⟨a,ha,φ,_,ht⟩ := hg k s hk hs
  have hll : b ≤ a := ge_of_tendsto ht (.of_forall fun _ => hs' _)
  exact not_lt_of_ge hll ((le_csSup hu ha).trans_lt hb)

structure Bracket {ι : Type} (A : Set ℝ) (I : ℕ → Set ι) (f g : ℕ → ι → ℝ)
    (m a b : ℕ → ℚ) : Prop where
  lo : ∀ i, ∃ r ∈ I i, (a i:ℝ) = f i r - m i ∧ ∀ s ∈ I i, f i r ≤ f i s
  hi : ∀ i, ∃ r ∈ I i, (b i:ℝ) = g i r + m i ∧ ∀ s ∈ I i, g i s ≤ g i r
  inside : ∀ i, ∀ x ∈ A, (a i:ℝ) ≤ x ∧ x ≤ (b i:ℝ)
  limits : Nested A (lower a) (upper b)

theorem bracket {ι : Type} {I : ℕ → Set ι} {f g : ℕ → ι → ℝ} {m : ℕ → ℚ}
    (ha : A.Nonempty) (hi : ∀ i, (I i).Finite) (hn : ∀ i, (I i).Nonempty)
    (hf : ∀ i r, ∃ v : ℚ, f i r = v) (hg : ∀ i r, ∃ v : ℚ, g i r = v)
    (hc : Cluster A I f) (hd : Cluster A I g)
    (hm : Tendsto (fun i => (m i:ℝ)) atTop (𝓝 0))
    (he : ∀ i, ∀ x ∈ A, ∃ r ∈ I i, f i r - m i ≤ x ∧ x ≤ g i r + m i) :
    ∃ a b, Bracket A I f g m a b := by
  classical
  have hmin (i : ℕ) : ∃ r ∈ I i, ∀ s ∈ I i, f i r ≤ f i s := by
    simpa only [Set.Finite.mem_toFinset] using (hi i).toFinset.exists_min_image (f i)
      ((hi i).toFinset_nonempty.mpr (hn i))
  have hmax (i : ℕ) : ∃ r ∈ I i, ∀ s ∈ I i, g i s ≤ g i r := by
    simpa only [Set.Finite.mem_toFinset] using (hi i).toFinset.exists_max_image (g i)
      ((hi i).toFinset_nonempty.mpr (hn i))
  choose u hu hu' using hmin
  choose v hv hv' using hmax
  choose l hl using fun i => hf i (u i)
  choose t ht using fun i => hg i (v i)
  let a := fun i => l i - m i
  let b := fun i => t i + m i
  have la (i) : (a i:ℝ) = f i (u i) - m i := by simp [a,hl]
  have ub (i) : (b i:ℝ) = g i (v i) + m i := by simp [b,ht]
  have inside (i) (x : ℝ) (hx : x ∈ A) : (a i:ℝ) ≤ x ∧ x ≤ (b i:ℝ) := by
    obtain ⟨s,hs,hl',hr'⟩ := he i x hx
    rw [la,ub]
    exact ⟨(sub_le_sub_right (hu' i s hs) _).trans hl',hr'.trans (add_le_add (hv' i s hs) le_rfl)⟩
  have hL : BddBelow A := ⟨a 0,fun x hx => (inside 0 x hx).1⟩
  have hU : BddAbove A := ⟨b 0,fun x hx => (inside 0 x hx).2⟩
  have LL (i) : (lower a i:ℝ) ≤ sInf A := by
    refine le_csInf ha ?_
    intro x hx
    induction i with
    | zero => exact (inside 0 x hx).1
    | succ i ih => rw [lower,Rat.cast_max];exact max_le ih (inside _ x hx).1
  have UU (i) : sSup A ≤ (upper b i:ℝ) := by
    refine csSup_le ha ?_
    intro x hx
    induction i with
    | zero => exact (inside 0 x hx).2
    | succ i ih => rw [upper,Rat.cast_min];exact le_min ih (inside _ x hx).2
  obtain ⟨x,hx⟩ := ha
  refine ⟨a,b,fun i => ⟨_,hu i,la i,hu' i⟩,fun i => ⟨_,hv i,ub i,hv' i⟩,inside,
    (lower_step _).1,(upper_step _).1,fun i => ⟨LL i,(csInf_le hL hx).trans (le_csSup hU hx),UU i⟩,
    tendsto_order.mpr ⟨?_,fun _ hh => .of_forall fun i => (LL i).trans_lt hh⟩,
    tendsto_order.mpr ⟨fun _ hh => .of_forall fun i => hh.trans_le (UU i),?_⟩⟩
  · intro y hy
    obtain ⟨z,hz,hz'⟩ := exists_between hy
    filter_upwards [smaller hc hz' hL,hm.eventually (gt_mem_nhds (sub_pos.mpr hz))] with i h1 h2
    have h3 : (a i:ℝ) ≤ lower a i := Rat.cast_le.mpr ((lower_step a).2 i)
    linarith [h1 _ (hu i),la i]
  intro y hy
  obtain ⟨z,hz,hz'⟩ := exists_between hy
  filter_upwards [larger hd hz hU,hm.eventually (gt_mem_nhds (sub_pos.mpr hz'))] with i h1 h2
  have h3 : (upper b i:ℝ) ≤ b i := Rat.cast_le.mpr ((upper_step b).2 i)
  linarith [h1 _ (hv i),ub i]

theorem width_zero {a b : ℕ → ℚ} (h : Nested A a b) {v : ℝ}
    (hv : sInf A = v) (hv' : sSup A = v) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (a i:ℝ) ≤ v ∧ v ≤ (b i:ℝ) ∧ (b i:ℝ)-a i < ε := by
  have ht := h.2.2.2.2.sub h.2.2.2.1
  rw [hv,hv',sub_self] at ht
  intro ε he
  filter_upwards [ht.eventually (gt_mem_nhds he)] with i hi
  exact ⟨(h.2.2.1 i).1.trans_eq hv,hv'.ge.trans (h.2.2.1 i).2.2,hi⟩
end Wits.Intervals

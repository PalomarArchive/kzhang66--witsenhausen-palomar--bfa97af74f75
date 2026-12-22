/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SearchStages

@[expose] public section
/- v8 L358 and L1086. Zero-based ordering of reduced rationals by
   |numerator| + denominator and then by value. Finite programs use
   only integer/rational operations on a bounded box. -/
namespace Wits.RationalOrder
set_option maxHeartbeats 130000
def size (a : ℚ) := a.num.natAbs + a.den
def earlier (a b : ℚ) := size a < size b ∨ (size a = size b ∧ a < b)
instance (a b : ℚ) : Decidable (earlier a b) := by unfold earlier; infer_instance
def box (n : ℕ) : Finset ℚ :=
  ((Finset.Icc (-(n:ℤ)) n) ×ˢ Finset.range (n+1)).image (fun t => (t.1:ℚ)/t.2)
def prior (b : ℚ) := (box (size b)).filter (fun a => earlier a b)
def index (b : ℚ) := (prior b).card
def atIndex (n : ℕ) := ∑ a ∈ (box (n+1)).filter (fun a => index a = n), a

theorem mem_box {a : ℚ} {n} (h : size a ≤ n) : a ∈ box n := by
  unfold size at h
  refine Finset.mem_image.mpr ⟨(a.num,a.den),?_,Rat.num_div_den a⟩
  rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_range]
  dsimp
  omega

theorem mem_prior {a b : ℚ} : a ∈ prior b ↔ earlier a b := by
  rw [prior,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨mem_box (h.elim (fun t => t.le) (fun t => t.1.le)),h⟩⟩

theorem earlier_trans {a b c : ℚ} (h : earlier a b) (g : earlier b c) : earlier a c := by
  rcases h with h|⟨h,hh⟩ <;> rcases g with g|⟨g,gg⟩
  · exact .inl (h.trans g)
  · exact .inl (h.trans_eq g)
  · exact .inl (h.trans_lt g)
  · exact .inr ⟨h.trans g,hh.trans gg⟩

theorem index_mono {a b : ℚ} (h : earlier a b) : index a < index b := by
  apply Finset.card_lt_card
  refine ⟨fun c hc => mem_prior.mpr (earlier_trans (mem_prior.mp hc) h),?_⟩
  intro he
  have hg := mem_prior.mp (he (mem_prior.mpr h))
  simp [earlier] at hg

theorem order_cases (a b : ℚ) : earlier a b ∨ a = b ∨ earlier b a := by
  rcases lt_trichotomy (size a) (size b) with h|h|h
  · exact .inl (.inl h)
  · rcases lt_trichotomy a b with t|t|t
    · exact .inl (.inr ⟨h,t⟩)
    · exact .inr (.inl t)
    exact .inr (.inr (.inr ⟨h.symm,t⟩))
  exact .inr (.inr (.inl h))

theorem index_injective : Function.Injective index := by
  intro a b hab
  rcases order_cases a b with h|h|h
  · exact ((index_mono h).ne hab).elim
  · exact h
  exact ((index_mono h).ne hab.symm).elim

theorem size_nat (n : ℕ) : size (n:ℚ) = n+1 := by simp [size]

theorem bounded (a : ℚ) : size a ≤ index a + 1 := by
  have h : (Finset.range (size a - 1)).card ≤ (prior a).card := by
    refine Finset.card_le_card_of_injOn (fun i : ℕ => (i:ℚ)) ?_ (Nat.cast_injective.injOn)
    intro i hi
    rw [Finset.mem_coe, Finset.mem_range] at hi
    exact mem_prior.mpr (.inl (by rw [size_nat];omega))
  rw [Finset.card_range] at h
  unfold index
  omega

theorem index_onto : Function.Surjective index := by
  classical
  intro n
  have hex : ∃ k : ℕ, n ≤ k ∧ ∃ a : ℚ, index a = k := by
    have he := bounded (n:ℚ)
    rw [size_nat] at he
    exact ⟨index n,by omega,n,rfl⟩
  obtain ⟨hn,a,ha⟩ := Nat.find_spec hex
  have h : (prior a).card ≤ (Finset.range n).card := by
    refine Finset.card_le_card_of_injOn index ?_ index_injective.injOn
    intro b hb
    apply Finset.mem_range.mpr
    by_contra! hc
    have hl := Nat.find_min' hex (m := index b) ⟨hc,b,rfl⟩
    exact not_le_of_gt ((index_mono (mem_prior.mp hb)).trans_eq ha) hl
  rw [Finset.card_range] at h
  exact ⟨a,le_antisymm h (hn.trans_eq ha.symm)⟩

theorem at_index (a : ℚ) : atIndex (index a) = a := by
  unfold atIndex
  have hm : a ∈ (box (index a+1)).filter (fun b => index b = index a) :=
    Finset.mem_filter.mpr ⟨mem_box (bounded a),rfl⟩
  refine Finset.sum_eq_single_of_mem (f := fun b : ℚ => b) a hm ?_
  intro b hb he
  exact (he (index_injective (Finset.mem_filter.mp hb).2)).elim

theorem index_at (n : ℕ) : index (atIndex n) = n := by
  obtain ⟨a,rfl⟩ := index_onto n
  rw [at_index]

theorem in_order {m n : ℕ} : earlier (atIndex m) (atIndex n) ↔ m < n := by
  have h1 := index_at m
  have h2 := index_at n
  constructor
  · intro h
    exact h1.symm.trans_lt ((index_mono h).trans_eq h2)
  intro h
  rcases order_cases (atIndex m) (atIndex n) with g|g|g
  · exact g
  · exact (h.ne (h1.symm.trans ((congrArg index g).trans h2))).elim
  exact (not_lt_of_ge h.le (h2.symm.trans_lt ((index_mono g).trans_eq h1))).elim

theorem first_N {n N : ℕ} (h : n < N) :
    (atIndex n).num.natAbs + (atIndex n).den ≤ N := by
  have hb := bounded (atIndex n)
  rw [index_at] at hb
  exact hb.trans h

noncomputable def states (i : ℕ) : ℝ := atIndex i
theorem states_injective : Function.Injective states :=
  Rat.cast_injective.comp (Function.LeftInverse.injective index_at)
theorem states_range : Set.range states = Set.range (Rat.cast : ℚ → ℝ) := by
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨q,rfl⟩
  exact ⟨index q,by simp [states,at_index]⟩
end Wits.RationalOrder

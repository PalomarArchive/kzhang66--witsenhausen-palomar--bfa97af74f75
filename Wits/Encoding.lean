/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Digits
public import Wits.Geometry

@[expose] public section
/- Section 3, with indices j,l starting at zero. Nat.pair is precisely the
   shell order (max(j,l),j,l). Even digits carry p, odd digits carry v. -/
open Set Filter Topology
noncomputable section
namespace Wits.Search
set_option maxHeartbeats 500000

def slot (j l : ℕ) (v : Bool) := 2*Nat.pair j l+v.toNat
def strand (r : Bits) (v : Bool) (j : ℕ) : Bits := fun l => r (slot j l v)
def pack (f : Bool → ℕ → Bits) : Bits := fun n =>
  f (decide (n%2 = 1)) (Nat.unpair (n/2)).1 (Nat.unpair (n/2)).2

theorem strand_pack (f : Bool → ℕ → Bits) (v : Bool) (j : ℕ) :
    strand (pack f) v j = f v j := by
  funext l
  have h : slot j l v / 2 = Nat.pair j l := by unfold slot; cases v <;> simp; omega
  have g : decide (slot j l v % 2 = 1) = v := by
    unfold slot
    cases v <;> simp
  simp only [strand,pack,h,g,Nat.unpair_pair]

theorem slot_full (n : ℕ) : ∃ j l v, slot j l v = n := by
  refine ⟨(Nat.unpair (n/2)).1, (Nat.unpair (n/2)).2, decide (n%2 = 1), ?_⟩
  unfold slot
  rw [Nat.pair_unpair]
  by_cases h : n%2=1 <;> simp [h] <;> omega

theorem prefix_square (j l N : ℕ) (v : Bool) : slot j l v < 2*N^2 ↔ j < N ∧ l < N := by
  unfold slot
  constructor
  · intro h
    by_contra! hc
    have hle : N ≤ max j l := by omega
    have ht := Nat.max_sq_add_min_le_pair j l
    have hs : N^2 ≤ max j l ^ 2 := Nat.pow_le_pow_left hle _
    omega
  · rintro ⟨hj,hl⟩
    have ht := Nat.pair_lt_max_add_one_sq j l
    have hs : (max j l+1)^2 ≤ N^2 := Nat.pow_le_pow_left (by omega) _
    cases v <;> simp <;> omega

def value (r : Bits) := limUnder atTop (coeff r)

theorem value_lim (r : Bits) : Tendsto (coeff r) atTop (𝓝 (value r)) := by
  have hb : BddAbove (range (fraction r)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨i,rfl⟩
    have h : fraction r i+(1/2:ℝ)^i ≤ fraction r 0+(1/2:ℝ)^0 :=
      pref_upper r (Nat.zero_le _)
    simp only [show fraction r 0 = 0 by simp [fraction,rank],pow_zero] at h
    linarith [show 0 < (1/2:ℝ)^i by positivity]
  have hl := tendsto_atTop_ciSup (pref_mono r) hb
  have hs : Tendsto (coeff r) atTop (𝓝 (1-2*⨆ i, fraction r i)) :=
    tendsto_const_nhds.sub (hl.const_mul _)
  unfold value
  rw [hs.limUnder_eq]
  exact hs

theorem value_unit (r : Bits) : |value r| ≤ 1 := by
  refine le_of_tendsto (value_lim r).abs (.of_forall fun i => ?_)
  have h : fraction r i+(1/2:ℝ)^i ≤ fraction r 0+(1/2:ℝ)^0 := pref_upper r (Nat.zero_le _)
  have hg : 0 ≤ fraction r i := by unfold fraction; positivity
  simp only [show fraction r 0 = 0 by simp [fraction,rank],pow_zero] at h
  change |coeff r i| ≤ 1
  unfold coeff
  rw [abs_le]
  constructor <;> linarith [show 0 < (1/2:ℝ)^i by positivity]

theorem all_rows (a : Bool → ℕ → ℝ) (ha : ∀ v j, |a v j| ≤ 1) :
    ∃ r : Bits, ∀ v j, value (strand r v j) = a v j := by
  choose f hf using fun v j => row_approx (a v j) (ha v j)
  refine ⟨pack f,fun v j => ?_⟩
  rw [strand_pack]
  exact (hf v j).2.limUnder_eq

theorem square_error {r s : Bits} {j N : ℕ} (h : rank r (2*N^2) = rank s (2*N^2))
    (hj : j < N) (v : Bool) : |value (strand r v j)-value (strand s v j)| ≤ 2*(1/2:ℝ)^N :=
  agreement (agree_rank (fun l hl => rank_agree h _ ((prefix_square j l N v).mpr ⟨hj,hl⟩)))
    (value_lim _) (value_lim _)

def changeV (r t : Bits) (j : ℕ) := pack fun v k => if v = true ∧ k = j then t else strand r v k

theorem change_effect (r t : Bits) (j k : ℕ) (v : Bool) :
    strand (changeV r t j) v k = if v = true ∧ k = j then t else strand r v k := by
  unfold changeV
  rw [strand_pack]

theorem before_change {r t : Bits} {j : ℕ} (h : Before r (changeV r t j)) :
    Before (strand r true j) t := by
  intro n
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    rcases ih.eq_or_lt with he|hlt
    · have h0 : rank r (slot j n true) = rank (changeV r t j) (slot j n true) := by
        apply agree_rank
        intro i hi
        obtain ⟨k,l,v,rfl⟩ := slot_full i
        change strand r v k l = strand (changeV r t j) v k l
        rw [change_effect]
        split
        · next e =>
            obtain ⟨rfl,rfl⟩ := e
            have hl : l < n := by
              by_contra! hc
              rcases hc.eq_or_lt with e|e
              · subst l; exact (lt_irrefl _ hi)
              have hh := Nat.pair_lt_pair_right k e
              unfold slot at hi
              omega
            exact rank_agree he l hl
        · rfl
      have hb := h (slot j n true+1)
      rw [rank,rank,h0] at hb
      change 2*_+(strand r true j n).toNat ≤ 2*_+(strand (changeV r t j) true j n).toNat at hb
      rw [change_effect, if_pos ⟨rfl,rfl⟩] at hb
      rw [rank,rank,he]
      omega
    · rw [rank,rank]
      cases strand r true j n <;> cases t n <;> simp <;> omega

theorem chosen_max {r t : Bits} {j : ℕ} (h : Before r (changeV r t j)) :
    value t ≤ value (strand r true j) :=
  row_order (before_change h) (value_lim _) (value_lim _)

end Wits.Search

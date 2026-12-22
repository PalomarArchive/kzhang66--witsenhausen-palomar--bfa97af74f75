/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineSplit
public import Wits.FineOne

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {C d f W e : ℝ} {I J : Set ℝ} {M : ℕ}

def Can (p : Parameters) (T : ℝ → ℝ) (I : Set ℝ) (W t : ℝ) :=
  ∃ N : ℕ, (N:ℝ)*t ≤ W ∧ Code p T I N (p.k^2/12*W*t^2)
def Supply (p : Parameters) (T : ℝ → ℝ) (I : Set ℝ) (W : ℝ) :=
  ∀ B : ℝ, W < B → ∀ᶠ t in 𝓝[>] (0:ℝ), Can p T I B t
theorem Can.increase (hc : Can p T I W t) (h : W ≤ B) : Can p T I B t := by
  obtain ⟨N,hn,hc⟩ := hc
  exact ⟨N,hn.trans h,hc.mono le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) (sq_nonneg _))⟩
theorem Can.union (h : Can p T I B t) (h' : Can p T J C t) (ht : T ∈ p.canonical)
    (hi : MeasurableSet I) (hj : MeasurableSet J) (hd : Disjoint I J) :
    Can p T (I ∪ J) (B+C) t := by
  obtain ⟨n,hn,hc⟩ := h
  obtain ⟨m,hm,hc'⟩ := h'
  refine ⟨n+m,by rw [Nat.cast_add,add_mul]; exact add_le_add hn hm,?_⟩
  exact (hc.combine hc' ht hi hj hd).mono le_rfl (le_of_eq (by ring))
theorem Supply.increase (h : Supply p T I W) (hw : W ≤ B) : Supply p T I B :=
  fun _ h' => h _ (hw.trans_lt h')
theorem Supply.union (h : Supply p T I B) (h' : Supply p T J C) (ht : T ∈ p.canonical)
    (hi : MeasurableSet I) (hj : MeasurableSet J) (hd : Disjoint I J) :
    Supply p T (I ∪ J) (B+C) := by
  intro w hw
  let e := (w-B-C)/2
  have he : 0 < e := by unfold e;linarith
  filter_upwards [h (B+e) (by linarith),h' (C+e) (by linarith)] with t ht1 ht2
  exact (ht1.union ht2 ht hi hj hd).increase (by unfold e;linarith)
theorem Supply.join (h : Supply p T (Ioc a m) B) (h' : Supply p T (Ioc m b) C)
    (ht : T ∈ p.canonical) (ha : a ≤ m) (hb : m ≤ b) : Supply p T (Ioc a b) (B+C) := by
  rw [← Ioc_union_Ioc_eq_Ioc ha hb]
  exact h.union h' ht measurableSet_Ioc measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)
theorem Supply.empty (p : Parameters) (T : ℝ → ℝ) : Supply p T ∅ 0 := by
  intro B h
  exact .of_forall fun t => ⟨0,by simpa using h.le,(Code.empty p T).mono le_rfl (by positivity)⟩

def pieces (W t : ℝ) := ⌊W/t⌋₊+1
theorem pieces_size (hw : 0 ≤ W) (ht : 0 < t) :
    W ≤ (pieces W t:ℝ)*t ∧ (pieces W t:ℝ)*t ≤ W+t := by
  rw [pieces,Nat.cast_add,Nat.cast_one]
  exact ⟨((div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (W/t))).le,
    by linarith [(le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hw ht.le))]⟩
theorem supply_of_cells {G : ℝ → ℝ} (ht : T ∈ p.canonical) (hg : CellBound p T G a b)
    (hab : a ≤ b) (hw : 0 ≤ W) (hw' : (b-a)^2*(G b-G a) ≤ W^3) :
    Supply p T (Ioc a b) W := by
  intro B hB
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr hB))] with t hx hx'
  change 0 < t at hx
  change t < B-W at hx'
  have h := pieces_size hw hx
  have hn : 0 < pieces W t := Nat.succ_pos _
  refine ⟨_,h.2.trans (by linarith),(split_code ht hg hab hn hw').mono le_rfl ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have h2 := pow_le_pow_left₀ hw h.1 2
  apply le_trans (b := p.k^2/12*W*((pieces W t:ℝ)*t)^2)
  · rw [pow_succ W 2,← mul_assoc]
    convert mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ p.k^2/12)) hw using 1
    ring
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB.le
    (by positivity : 0 ≤ p.k^2/12)) (sq_nonneg ((pieces W t:ℝ)*t)) using 1
  ring

end Wits.Gaussian.Fine

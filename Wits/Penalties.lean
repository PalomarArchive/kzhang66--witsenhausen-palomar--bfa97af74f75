/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Encoding

@[expose] public section
/- Vanishing of all penalties in (4.4) and largest-minimizer selection.
   R, T and base depend only on the p coefficients. A is the positive
   signal amplitude. x may be any sequence of test points. -/
open Filter Topology
noncomputable section
namespace Wits.Search
set_option maxHeartbeats 500000

abbrev Profile := {a : ℕ → ℝ // ∀ j, |a j| ≤ 1}
def profile (r : Bits) : Profile := ⟨fun j => value (strand r false j),fun _ => value_unit _⟩

structure Tests where
  x : ℕ → ℝ
  K : ℝ
  A : ℕ → ℝ
  pos : ∀ j, 0 < A j
  R : Profile → ℝ → ℝ
  T : Profile → ℝ → ℝ
  last : ∀ a j, Last K (R a) (x j) (T a (x j))
  bound : ∀ a j, |T a (x j)| ≤ A j
  base : Profile → ℝ

namespace Tests
variable (c : Tests)
def V (r : Bits) (j : ℕ) := c.A j * value (strand r true j)
def gap (a : Profile) (j : ℕ) (v : ℝ) :=
  row c.K (c.R a) (c.x j) v - row c.K (c.R a) (c.x j) (c.T a (c.x j))
def weight (j : ℕ) := (1/2:ℝ)^(j+1+⌈(c.x j)^2⌉₊)
def charge (r : Bits) (j : ℕ) := c.weight j * min 1 (c.gap (profile r) j (c.V r j))
def total (r : Bits) := c.base (profile r) + ∑' j, c.charge r j

theorem weight_pos (j : ℕ) : 0 < c.weight j := by unfold weight; positivity

theorem charge_nonneg (r : Bits) (j : ℕ) : 0 ≤ c.charge r j :=
  mul_nonneg (c.weight_pos j).le (le_min zero_le_one (sub_nonneg.mpr ((c.last _ j).1 _)))

theorem charge_sum (r : Bits) : Summable (c.charge r) := by
  refine Summable.of_nonneg_of_le (c.charge_nonneg r) ?_
    (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
  intro j
  apply (mul_le_of_le_one_right (c.weight_pos j).le (min_le_left _ _)).trans
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem drop_penalties (r : Bits) : c.base (profile r) ≤ c.total r :=
  le_add_of_nonneg_right (tsum_nonneg (c.charge_nonneg r))

theorem zero_charge (r : Bits) (j : ℕ) :
    c.charge r j = 0 ↔ Opt c.K (c.R (profile r)) (c.x j) (c.V r j) := by
  have h := (c.last (profile r) j).1
  unfold charge gap
  rw [mul_eq_zero,or_iff_right (c.weight_pos j).ne']
  constructor
  · intro he
    have hb := le_of_not_gt (fun hp => (lt_irrefl (0:ℝ)) ((lt_min zero_lt_one hp).trans_eq he))
    intro z
    exact le_trans (sub_nonpos.mp hb) (h z)
  · intro hh
    rw [sub_eq_zero.mpr (le_antisymm (hh _) (h _)),min_eq_right zero_le_one]

theorem zero_iff (r : Bits) : c.total r = c.base (profile r) ↔
    ∀ j, Opt c.K (c.R (profile r)) (c.x j) (c.V r j) := by
  unfold total
  rw [add_eq_left]
  constructor
  · intro he j
    refine (c.zero_charge r j).mp (le_antisymm ?_ (c.charge_nonneg r j))
    exact ((c.charge_sum r).le_tsum j (fun k _ => c.charge_nonneg r k)).trans_eq he
  · intro h
    simp_rw [show ∀ j, c.charge r j = 0 from fun j => (c.zero_charge r j).mpr (h j)]
    simp

theorem fits (a : Profile) (j : ℕ) : |c.T a (c.x j)/c.A j| ≤ 1 := by
  rw [abs_div,abs_of_pos (c.pos j),div_le_one (c.pos j)]
  exact c.bound a j

theorem joint_representation (a : Profile) :
    ∃ r, profile r = a ∧ (∀ j, c.V r j = c.T a (c.x j)) ∧ c.total r = c.base a := by
  let d := fun (v : Bool) (j : ℕ) => if v then c.T a (c.x j)/c.A j else a.val j
  have hd (v : Bool) (j : ℕ) : |d v j| ≤ 1 := by
    cases v
    · exact a.property j
    · exact c.fits a j
  obtain ⟨r,hr⟩ := all_rows d hd
  have hp : profile r = a := Subtype.ext (funext (hr false))
  have hv (j) : c.V r j = c.T a (c.x j) := by
    unfold V
    rw [hr]
    simp only [d,if_true]
    exact mul_div_cancel₀ _ (c.pos j).ne'
  refine ⟨r,hp,hv,?_⟩
  rw [← hp, c.zero_iff]
  intro j
  rw [hp,hv]
  exact (c.last a j).1

theorem minimizing_rows {r : Bits} (hb : ∀ t, c.total r ≤ c.total t) :
    c.total r = c.base (profile r) ∧ ∀ j, Opt c.K (c.R (profile r)) (c.x j) (c.V r j) := by
  obtain ⟨s,_,_,hs⟩ := c.joint_representation (profile r)
  have he := le_antisymm ((hb s).trans_eq hs) (c.drop_penalties r)
  exact ⟨he,(c.zero_iff r).mp he⟩

theorem lex_largest {r : Bits} (hb : ∀ t, c.total r ≤ c.total t)
    (hl : ∀ s, (∀ t, c.total s ≤ c.total t) → Before r s) (j : ℕ) :
    c.V r j = c.T (profile r) (c.x j) := by
  obtain ⟨he,ho⟩ := c.minimizing_rows hb
  refine le_antisymm ((c.last _ j).2 _ (ho j)) ?_
  obtain ⟨t,_,ht⟩ := row_approx _ (c.fits (profile r) j)
  have ht' : c.A j * value t = c.T (profile r) (c.x j) := by
    rw [show value t = _ from ht.limUnder_eq]
    exact mul_div_cancel₀ _ (c.pos j).ne'
  have hp : profile (changeV r t j) = profile r := by
    apply Subtype.ext
    funext k
    simp [profile,change_effect]
  have hv : c.total (changeV r t j) = c.base (profile r) := by
    apply Eq.trans _ (congrArg c.base hp)
    rw [c.zero_iff]
    intro k
    rw [hp]
    unfold V
    rw [change_effect]
    by_cases e : k = j
    · subst k
      rw [if_pos ⟨rfl,rfl⟩,ht']
      exact (c.last _ _).1
    · rw [if_neg (fun h => e h.2)]
      exact ho k
  have hh := hl (changeV r t j) (fun u => hv.le.trans (he.ge.trans (hb u)))
  exact ht'.ge.trans (mul_le_mul_of_nonneg_left (chosen_max hh) (c.pos j).le)

theorem search_largest (d : Data) (h : d.F = c.total) :
    ∃ r, Tendsto d.seq atTop (𝓝 r) ∧ d.best r ∧ c.total r = c.base (profile r) ∧
      ∀ j, c.V r j = c.T (profile r) (c.x j) := by
  obtain ⟨r,ht,hb,hl⟩ := d.limit_least
  have hf (s : Bits) : d.best s ↔ ∀ t, c.total s ≤ c.total t := by unfold Data.best; rw [h]
  have g := (hf r).mp hb
  exact ⟨r,ht,hb,(c.minimizing_rows g).1,c.lex_largest g (fun s hs => hl s ((hf s).mpr hs))⟩
end Tests
end Wits.Search

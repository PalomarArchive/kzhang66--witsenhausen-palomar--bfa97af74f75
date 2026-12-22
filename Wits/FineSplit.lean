/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineCode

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

variable {G : ℝ → ℝ}
def CellBound (p : Parameters) (T G : ℝ → ℝ) (a b : ℝ) :=
  ∀ u v, a ≤ u → u ≤ v → v ≤ b →
    Code p T (Ioc u v) 1 (p.k^2/12*(v-u)^2*(G v-G u))

theorem tiled (ht : T ∈ p.canonical) (hg : CellBound p T G a b) (hd : 0 ≤ d)
    (hb : a+(N:ℝ)*d ≤ b) :
    Code p T (Ioc a (a+(N:ℝ)*d)) N (p.k^2/12*d^2*(G (a+(N:ℝ)*d)-G a)) := by
  induction N with
  | zero => simpa using Code.empty p T
  | succ n ih =>
    rw [Nat.cast_succ] at hb ⊢
    have h1 : a ≤ a+(n:ℝ)*d := le_add_of_nonneg_right (by positivity)
    have h2 : a+(n:ℝ)*d ≤ a+((n:ℝ)+1)*d := by linarith
    have h := (ih (h2.trans hb)).combine (hg _ _ h1 h2 hb) ht measurableSet_Ioc
      measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)
    rw [Ioc_union_Ioc_eq_Ioc h1 h2] at h
    apply h.mono le_rfl
    rw [show a+((n:ℝ)+1)*d-(a+(n:ℝ)*d) = d by ring]
    exact le_of_eq (by ring)

theorem split_code (ht : T ∈ p.canonical) (hg : CellBound p T G a b) (hab : a ≤ b)
    (hn : 0 < N) (hw : (b-a)^2*(G b-G a) ≤ W^3) :
    Code p T (Ioc a b) N (p.k^2/12*W^3/(N:ℝ)^2) := by
  have hN : 0 < (N:ℝ) := by positivity
  let d := (b-a)/(N:ℝ)
  have h : a+(N:ℝ)*d = b := by unfold d;field_simp;ring
  have hc := tiled ht hg (div_nonneg (sub_nonneg.mpr hab) hN.le) h.le
  change Code _ _ (Ioc a (a+(N:ℝ)*d)) _ (_*d^2*(G (a+(N:ℝ)*d)-G a)) at hc
  rw [h] at hc
  apply hc.mono le_rfl
  unfold d
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ p.k^2/12))
  exact le_of_eq (by field_simp)

end Wits.Gaussian.Fine

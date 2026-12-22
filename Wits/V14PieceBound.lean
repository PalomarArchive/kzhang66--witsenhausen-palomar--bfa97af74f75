/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14GlueIntervals

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search V13.Design
variable {p : Parameters} {T S H : ℝ → ℝ} {K : Set ℝ}
variable {a b t w ε δ : ℝ} {C : Finset ℝ}
variable {α x : ℝ} {I : Set ℝ}
open V13.Design.Mesh
variable {U Hs : ℕ → ℝ → ℝ} {D : ℕ → Finset ℝ} {F : ℝ → ℝ}

structure PieceSequence (p : Parameters) (T : ℝ → ℝ) (U Hs : ℕ → ℝ → ℝ)
    (D : ℕ → Finset ℝ) : Prop where
  opt : T ∈ p.canonical
  off : ∀ᶠ n in atTop, affineAway (U n) (D n)
  gap : ∀ n, Integrable (lost p (U n)) ∧ (∀ x, 0 ≤ lost p (U n) x) ∧
    (∫ x, lost p (U n) x) ≤ p.cost (U n) (Hs n) - p.optimum
  bound : ∀ I : Set ℝ, IsCompact I → I.Nonempty → IsPreconnected I →
    I ⊆ clear T → 0 < curvatureFloor T I → ∀ ε ∈ Ioo (0:ℝ) 1,
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop, shortBound p T (U n) I ε δ

def pieceBound (p : Parameters) (U : ℕ → ℝ → ℝ) (D : ℕ → Finset ℝ)
    (F : ℝ → ℝ) (a b : ℝ) :=
  ∃ N : ℕ, ∀ᶠ n in atTop, ∀ w : ℝ, 0 ≤ w →
    tangent w (∫ x in Ioc a b, F x) (((inside (D n) a b).card:ℝ) + N) ≤
      720 * ∫ x in Ioc a b, lost p (U n) x

theorem PieceSequence.join (s : PieceSequence p T U Hs D) (hi : Integrable F)
    (hat : a < t) (htb : t < b) (hl : pieceBound p U D F a t)
    (hr : pieceBound p U D F t b) : pieceBound p U D F a b := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  refine ⟨l+r,?_⟩
  filter_upwards [hl,hr] with n hn hn'
  intro w hw
  have hu := (sum_inside (D n) a b t).resolve_right (not_not.mpr ⟨hat.le,htb.le⟩)
  have hm : ((inside (D n) a t).card:ℝ) + (inside (D n) t b).card ≤
      (inside (D n) a b).card := by exact_mod_cast hu
  have hj := (s.gap n).1
  rw [← Ioc_union_Ioc_eq_Ioc hat.le htb.le,setIntegral_union
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi.integrableOn hi.integrableOn,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hj.integrableOn hj.integrableOn, mul_add]
  refine le_trans ?_ (add_le_add (hn w hw) (hn' w hw))
  unfold tangent
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hm (pow_nonneg hw 5)]

theorem PieceSequence.empty (s : PieceSequence p T U Hs D)
    (hh : ∀ x ∈ Ioc a b, F x = 0) : pieceBound p U D F a b := by
  refine ⟨0,.of_forall fun n w hw => ?_⟩
  have hz : (∫ x in Ioc a b, F x) = 0 := setIntegral_eq_zero_of_forall_eq_zero hh
  have hm : 0 ≤ ∫ x in Ioc a b, lost p (U n) x := setIntegral_nonneg measurableSet_Ioc
    (fun x _ => (s.gap n).2.1 x)
  rw [hz,tangent,mul_zero,zero_sub]
  exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)

end Wits.Gaussian.V14

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14RoughRate

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Central Fine Function V13.Inverse V13.Refit
variable {p : Parameters} {a b l t v x y q ε c d z r w N : ℝ} {S T P : ℝ → ℝ}
variable {n i j m : ℕ} {C D : Finset ℝ}

def bandState (p : Parameters) (T : ℝ → ℝ) (x : ℝ) :=
  bandCum p (2*p.σ) (T x)

theorem edge_le (ht : T ∈ p.canonical) (a b : ℝ) :
    edgeMass p T a b ≤ bandState p T b - bandState p T a := by
  have hm := (V13.Tail.self_best ht).strict.monotone
  exact sub_le_sub (cum_mono p _ (hm.leftLim_le le_rfl)) (cum_mono p _ (hm.le_rightLim le_rfl))

theorem choose_core (ht : T ∈ p.canonical) (he : 0 < ε) :
    ∃ a b, a < b ∧ (∀ x, edgeMass p T x a < ε) ∧ (∀ y, edgeMass p T b y < ε) := by
  let f := bandState p T
  have hl : BddBelow (range f) := ⟨0,by rintro _ ⟨x,rfl⟩; exact (cum_bounds p _ _).1⟩
  have hr : BddAbove (range f) :=
    ⟨totalBands p (2*p.σ),by rintro _ ⟨x,rfl⟩; exact (cum_bounds p _ _).2⟩
  have hm : Monotone f := (cum_mono p _).comp (V13.Tail.self_best ht).strict.monotone
  obtain ⟨a,ha⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf f) he)
  obtain ⟨b,hb⟩ := exists_lt_of_lt_ciSup (sub_lt_self (iSup f) he)
  let z := max b (a+1)
  refine ⟨a,z,(lt_add_one a).trans_le (le_max_right _ _),?_,?_⟩
  · intro x
    refine (edge_le ht x a).trans_lt ?_
    change f a - f x < ε
    linarith only [ha,ciInf_le hl x]
  intro y
  refine (edge_le ht z y).trans_lt ?_
  change f y - f z < ε
  linarith only [hb,le_ciSup hr y,hm (show b ≤ z from le_max_left _ _)]

theorem cutoff_top : Tendsto cutoff atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/4)).comp tendsto_natCast_atTop_atTop

theorem scale_top (hz : 0 < z) : Tendsto (fun m : ℕ => (m:ℝ)/z) atTop atTop := by
  simp_rw [div_eq_mul_inv]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (inv_pos.mpr hz)

end Wits.Gaussian.V14

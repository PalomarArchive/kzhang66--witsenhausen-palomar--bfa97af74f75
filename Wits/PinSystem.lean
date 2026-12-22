/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PinModel

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {E : Set ℝ} (H : Branch p a b) {M : Mesh a b n}

open scoped Classical in
def system (M : Mesh a b n) (E : Set ℝ) : Vec n →ₗ[ℝ] Vec n where
  toFun q j := if M.edge j ∈ E then q j else H.gram M q j
  map_add' q v := by
    ext j
    simp only [Pi.add_apply, map_add]
    split <;> rfl
  map_smul' c q := by
    ext j
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,map_smul]
    split <;> rfl

theorem system_surj (M : Mesh a b n) (E : Set ℝ) : Function.Surjective (H.system M E) := by
  classical
  apply LinearMap.surjective_of_injective
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro q hq
  have hq' : H.system M E q = 0 := hq
  have hc := M.continuous (synth_affine M q)
  have he : H.pair (synth M q) (synth M q) = 0 := by
    rw [H.synth_pair M q hc]
    apply Finset.sum_eq_zero
    intro j _
    have hr : (if M.edge j ∈ E then q j else H.gram M q j) = 0 := congrFun hq' j
    split at hr
    · rw [hr,zero_mul]
    exact mul_eq_zero_of_right _ hr
  have hz := H.pair_zero hc he
  change q = 0
  ext i
  exact (synth_node M q i).symm.trans (hz (M.node (Nat.le_of_lt_succ i.isLt)))
end Branch


end Wits.Gaussian.Spline

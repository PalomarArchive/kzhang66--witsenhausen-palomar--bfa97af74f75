/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffNode

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable (H : Branch p a b) {M : Mesh a b n}

def force (M : Mesh a b n) (P : ℝ → ℝ) (x y : ℝ) :=
  (H.shift n P x * (n:ℝ)^2) * (H.w y*(H.T y-P y)*nodeTest M x y)
theorem force_cont (hp : M.affine P) (x : ℝ) :
    ContinuousOn (H.force M P x) (Icc a b) :=
  continuousOn_const.mul ((H.wc.mul (H.cont.sub (M.continuous hp))).mul
    (M.line_cont _).continuousOn)
theorem force_zero (hp : H.projects M P) (x : ℝ) :
    (∫ y in Icc a b, H.force M P x y) = 0 := by
  unfold force nodeTest
  rw [integral_const_mul,H.normal hp (M.line_affine _),mul_zero]

theorem zero_away (hi : i < n) (hx : ¬ incident M i x) :
    (∫ y in M.edge i..M.edge (i+1), H.force M P x y) = 0 := by
  rw [M.unit_int hi]
  have h : (∫ z in (-(1:ℝ)/2)..(1/2), H.force M P x (M.atZ i z)) = ∫ _z in (-(1:ℝ)/2)..(1/2), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : -(1:ℝ)/2 ≤ 1/2)]
    intro z hz
    unfold incident at hx
    push_neg at hx
    dsimp only [force]
    rw [tip_formula (M := M) hi hz]
    simp [tip,hx.1,hx.2,blend]
  rw [h]
  simp

theorem force_side (hp : M.affine P) (hi : i < n) (hx : incident M i x)
    (hm : ∀ j ≤ n, |H.shift n P (M.edge j)| ≤ |H.shift n P x|)
    (hc : 0 < c) (hb : c ≤ |H.shift n P x|)
    (hd : ∀ s, |H.defect M i s| < c*H.margin M i s) :
    0 < (∫ y in M.edge i..M.edge (i+1), H.force M P x y) := by
  obtain ⟨s,y,hy,he⟩ := H.opposite hi hx hm
  rw [M.unit_int hi]
  apply mul_pos (M.positive hi)
  apply (margin_pos hc hb (hd s)).trans_le
  unfold defect margin avg
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((zone_ii (H.defect_cont M hi s)).const_mul _)
      ((zone_ii (H.margin_cont M hi s)).const_mul _)]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (((zone_ii (H.defect_cont M hi s)).const_mul _).add
      ((zone_ii (H.margin_cont M hi s)).const_mul _))
    (zone_ii (pull M hi (H.force_cont hp x)))
  intro z hz
  have hw := H.wp (M.subset hi (M.z_mem hi hz))
  have h := local_row (g := H.corrected M i z) hw.le
    (side_bounds s hz).1 (side_bounds s hz).2 hy
  rw [← (he z hz).2,← H.split_scaled hp hi hz] at h
  unfold difference force
  rw [(he z hz).1]
  exact h.trans_eq (by ring)
end Branch

end Wits.Gaussian.Spline.Off

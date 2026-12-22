/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffZoom

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

theorem pull (M : Mesh a b n) (hi : i < n) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun z => f (M.atZ i z)) zone :=
  hf.comp (show Continuous (M.atZ i) by unfold Mesh.atZ;fun_prop).continuousOn
    (fun _ hz => M.subset hi (M.z_mem hi hz))

def jet (H : Branch p a b) (u y : ℝ) :=
  H.T y-H.T u-(y-u)*H.d u-(y-u)^2*H.q u/2
def corrected (H : Branch p a b) (M : Mesh a b n) (i : ℕ) (z : ℝ) :=
  let l := M.edge i
  let u := M.edge (i+1)
  let t := z+1/2
  (n:ℝ)^2*(H.T (M.atZ i z)-blend (H.T l) (H.T u) t) + blend (H.bias l) (H.bias u) t

theorem jet_bound_cell (M : Mesh a b n) (hi : i < n)
    (hb : 0 < B) (hb' : ∀ x ∈ Icc a b, |H.j x| ≤ B)
    (hy : y ∈ M.cell i) : |H.jet (M.edge i) y| ≤ B*(M.width i)^3 :=
  quadratic_jet (convex_Icc _ _) (fun _ _ hx hz => M.offset hi hx hz)
    (fun _ h => (H.first _ (M.subset hi h)).mono (M.subset hi))
    (fun _ h => (H.second _ (M.subset hi h)).mono (M.subset hi))
    (fun _ h => (H.third _ (M.subset hi h)).mono (M.subset hi))
    (fun x h => hb' x (M.subset hi h)) hb.le (left_mem_Icc.mpr (M.inc _ hi).le) hy

namespace Zoom
variable (Z : H.Zoom M r x)
include Z
theorem scale :
    Tendsto (fun n => (L n:ℝ)*(M n).width (r n)) atTop (𝓝 (1/H.ρ x)) := by
  choose z hz he using fun n => avg_mean (pull (M n) (Z.index n) H.dens_cont)
  apply (tendsto_const_nhds.div (Z.at_z H.dens_cont hz) (H.dens_pos x Z.base).ne').congr'
  filter_upwards with n
  have hh := Z.equal n _ (Z.index n)
  rw [(M n).unit_int (Z.index n),← avg,he n] at hh
  have hp := H.dens_pos _ ((M n).subset (Z.index n) ((M n).z_mem (Z.index n) (hz n)))
  have hN := (M n).hn
  symm
  apply (eq_div_iff hp.ne').mpr
  rw [mul_assoc,hh,mul_one_div_cancel (by positivity)]

theorem small_jet (hh : ∀ n, X n ∈ (M n).cell (r n)) :
    Tendsto (fun n => (L n:ℝ)^2*H.jet ((M n).edge (r n)) (X n)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hj⟩ := H.jet_bound
  have hu := ((Z.scale.pow 2).mul Z.width).const_mul B
  rw [mul_zero,mul_zero] at hu
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) _ hu
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (jet_bound_cell (M n) (Z.index n) hB hj (hh n))
    (sq_nonneg _)).trans
  exact le_of_eq (by ring)
end Zoom
end Branch

end Wits.Gaussian.Spline.Off

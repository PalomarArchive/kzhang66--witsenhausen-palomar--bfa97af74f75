/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13C2Distance

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

open Branch
variable {D : Branch p a b}
namespace Probe
variable {H : Probe D} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

theorem test_bound (M : Mesh a b n) (hi : i < n) (x : ℝ) (hz : z ∈ zone) :
    |nodeTest M x (M.atZ i z)| ≤ 1 := by
  rw [tip_formula hi hz]
  unfold blend tip
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [hz.1,hz.2]

def rhs (H : Probe D) (M : Mesh a b n) (x y : ℝ) :=
  D.w y*(H.T y - M.line H.T y)*nodeTest M x y
theorem rhs_cont (H : Probe D) (M : Mesh a b n) (x : ℝ) :
    ContinuousOn (H.rhs M x) (Icc a b) :=
  (D.wc.mul (H.cont.sub (M.line_cont H.T).continuousOn)).mul (M.line_cont _).continuousOn

theorem rhs_away (H : Probe D) (M : Mesh a b n) (hi : i < n) (hx : ¬incident M i x) :
    (∫ y in M.edge i..M.edge (i+1), H.rhs M x y) = 0 := by
  rw [M.unit_int hi]
  obtain ⟨z,hz,he⟩ := avg_mean (pull M hi (H.rhs_cont M x))
  rw [←show avg (fun z => H.rhs M x (M.atZ i z)) =
      (∫ z in (-(1:ℝ)/2)..(1/2), H.rhs M x (M.atZ i z)) from rfl,he]
  unfold incident at hx
  push_neg at hx
  unfold rhs
  rw [tip_formula hi hz]
  simp [tip,hx.1,hx.2,blend]

theorem rhs_cell (H : Probe D) :
    ∃ C > 0, ∀ {n} {M : Mesh a b n}, D.graded M → ∀ i < n, ∀ x : ℝ,
      |∫ y in M.edge i..M.edge (i+1), H.rhs M x y| ≤ C/(n:ℝ)^3 := by
  obtain ⟨R,hR,hr⟩ := D.width_le
  obtain ⟨W,hW,hw⟩ := cont_bound D.wc
  obtain ⟨Q,hQ,hq⟩ := cont_bound H.smooth.cont
  refine ⟨R*(W*Q)*R^2,by positivity,?_⟩
  intro n M hg i hi x
  have hn := M.hn
  obtain ⟨z,hz,he⟩ := avg_mean (pull M hi (H.rhs_cont M x))
  have hz' := M.subset hi (M.z_mem hi hz)
  have ht := interp_grid hQ.le H.smooth.first H.smooth.second hq (hr hg) hz'
  rw [abs_sub_comm] at ht
  rw [M.unit_int hi]
  change |M.width i * avg _| ≤ _
  rw [he,rhs,abs_mul,abs_of_pos (M.positive hi),abs_mul,abs_mul]
  apply (mul_le_mul (hr hg _ hi)
    (mul_le_mul (mul_le_mul (hw _ hz') ht (abs_nonneg _) hW.le)
      (test_bound M hi x hz) (abs_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)
end Probe
end Wits.Gaussian.Spline.Off

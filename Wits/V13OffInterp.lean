/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffUniform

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

theorem cont_bound (hf : ContinuousOn f (Icc a b)) :
    ∃ C > 0, ∀ x ∈ Icc a b, |f x| ≤ C := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨|D|+1,by positivity,fun x hx => (Real.norm_eq_abs _).ge.trans
    ((hD x hx).trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one)))⟩

theorem interp_grid {M : Mesh a b n} (hb : 0 ≤ B)
    (hf : ∀ z ∈ Icc a b, HasDerivWithinAt f (g z) (Icc a b) z)
    (hg : ∀ z ∈ Icc a b, HasDerivWithinAt g (h z) (Icc a b) z)
    (hh : ∀ z ∈ Icc a b, |h z| ≤ B)
    {D : ℝ} (hw : ∀ i < n, M.width i ≤ D/(n:ℝ)) (hx : x ∈ Icc a b) :
    |M.line f x-f x| ≤ B*(D/(n:ℝ))^2 := by
  obtain ⟨i,hi,hx⟩ := M.cover hx
  obtain ⟨t,ht,rfl⟩ := M.coordinate hi hx
  rw [M.line_cell f hi ht]
  apply (interpolation (M.inc i hi).le ht.1 ht.2
    (fun z hz => (hf z (M.subset hi hz)).mono (M.subset hi))
    (fun z hz => (hg z (M.subset hi hz)).mono (M.subset hi))
    (fun z hz => hh z (M.subset hi hz)) hb).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (M.positive hi).le (hw i hi) 2) hb

theorem interp_nodes {M : Mesh a b n} (hp : M.affine P)
    (hn : ∀ i ≤ n, |P (M.edge i)-f (M.edge i)| ≤ B) (hx : x ∈ Icc a b) :
    |P x-M.line f x| ≤ B := by
  obtain ⟨i,hi,hx⟩ := M.cover hx
  obtain ⟨t,ht,rfl⟩ := M.coordinate hi hx
  rw [M.line_cell f hi ht,hp i hi t ht]
  have ht' := sub_nonneg.mpr ht.2
  unfold blend
  rw [abs_le]
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp (hn _ hi.le)).1 ht'
  have h4 := mul_le_mul_of_nonneg_left (abs_le.mp (hn _ hi)).1 ht.1
  have h5 := mul_le_mul_of_nonneg_left (abs_le.mp (hn _ hi.le)).2 ht'
  have h6 := mul_le_mul_of_nonneg_left (abs_le.mp (hn _ hi)).2 ht.1
  constructor <;> linarith only [h3,h4,h5,h6]

theorem uniform_error (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc a b, |U n x - H.T x| ≤ C/(L n:ℝ)^2 := by
  obtain ⟨D,hD,hd⟩ := H.width_le
  obtain ⟨B,hB,hb⟩ := cont_bound H.bc
  obtain ⟨Q,hQ,hq⟩ := cont_bound H.qc
  refine ⟨1+B+Q*D^2,by positivity,?_⟩
  filter_upwards [nodal_bound hl hg hp one_pos] with n hn
  have hN := (M n).hn
  have hh (i) (hi : i ≤ L n) :
      |U n ((M n).edge i)-H.T ((M n).edge i)| ≤ (1+B)/(L n:ℝ)^2 := by
    have h := (abs_sub_le ((L n:ℝ)^2*(H.T ((M n).edge i)-U n ((M n).edge i)))
      (H.bias ((M n).edge i)) 0).trans
        (add_le_add (hn i hi).le (by rw [sub_zero];exact hb _ ((M n).node hi) : |H.bias ((M n).edge i)-0| ≤ B))
    rw [sub_zero,abs_mul,abs_of_nonneg (sq_nonneg _)] at h
    rw [abs_sub_comm,le_div_iff₀' (by positivity)]
    exact h
  intro x hx
  apply (abs_sub_le (U n x) ((M n).line H.T x) (H.T x)).trans
  apply (add_le_add (interp_nodes (hp n).2.1 hh hx)
    (interp_grid hQ.le H.first H.second hq (hd (hg n)) hx)).trans
  exact le_of_eq (by rw [div_pow];ring)
end Branch

end Wits.Gaussian.Spline.Off

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CurveIntegral

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

/- C³ is encoded by the three one-sided derivative identities on the closed
   interval with a continuous last derivative. No smoothness off it. -/
structure Branch (p : Parameters) (a b : ℝ) where
  T : ℝ → ℝ
  d : ℝ → ℝ
  q : ℝ → ℝ
  j : ℝ → ℝ
  ρ : ℝ → ℝ
  ab : a < b
  meas : Measurable T
  moment : Integrable (fun x => T x ^2) p.source
  first : ∀ x ∈ Icc a b, HasDerivWithinAt T (d x) (Icc a b) x
  second : ∀ x ∈ Icc a b, HasDerivWithinAt d (q x) (Icc a b) x
  third : ∀ x ∈ Icc a b, HasDerivWithinAt q (j x) (Icc a b) x
  last : ContinuousOn j (Icc a b)
  positive : ∀ x ∈ Icc a b, 0 < d x
  stat : ∀ x ∈ Icc a b, 2*p.k^2*(T x-x)+deriv (R (p.fit T)) (T x) = 0
  dens_pos : ∀ x ∈ Icc a b, 0 < ρ x
  dens_cont : ContinuousOn ρ (Icc a b)
  prob : (∫ x in Icc a b, ρ x) = 1

namespace Branch
variable (H : Branch p a b)
def w (x : ℝ) := p.k^2*dens p x/H.d x
def bias (x : ℝ) := H.q x/(12*H.ρ x^2)
def coeff (x : ℝ) := H.w x*H.q x^2/H.ρ x^4/720
def graded (M : Mesh a b n) :=
  ∀ i < n, (∫ x in M.edge i..M.edge (i+1), H.ρ x) = 1/(n:ℝ)
def normErr (P : ℝ → ℝ) := ∫ x in Icc a b, H.w x*(H.T x-P x)^2
def projects (M : Mesh a b n) (P : ℝ → ℝ) :=
  (∀ x ∉ Icc a b, P x = H.T x) ∧ M.affine P ∧
  ∀ V, M.affine V → H.normErr P ≤ H.normErr V

theorem cont : ContinuousOn H.T (Icc a b) := fun x h => (H.first x h).continuousWithinAt
theorem dc : ContinuousOn H.d (Icc a b) := fun x h => (H.second x h).continuousWithinAt
theorem qc : ContinuousOn H.q (Icc a b) := fun x h => (H.third x h).continuousWithinAt
theorem wc : ContinuousOn H.w (Icc a b) :=
  (continuousOn_const.mul (Fine.d_cont p).continuousOn).div H.dc (fun x h => (H.positive x h).ne')
theorem wp (hx : x ∈ Icc a b) : 0 < H.w x :=
  div_pos (mul_pos p.Kpos (Fine.d_pos ..)) (H.positive x hx)
theorem bc : ContinuousOn H.bias (Icc a b) :=
  H.qc.div (continuousOn_const.mul (H.dens_cont.pow 2)) (fun x h => by
    have := H.dens_pos x h; positivity)
theorem cc : ContinuousOn H.coeff (Icc a b) :=
  ((H.wc.mul (H.qc.pow 2)).div (H.dens_cont.pow 4)
    (fun x h => pow_ne_zero _ (H.dens_pos x h).ne')).div_const _
theorem dens_min : ∃ r > 0, ∀ x ∈ Icc a b, r ≤ H.ρ x := by
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr H.ab.le) H.dens_cont
  exact ⟨_,H.dens_pos z hz,fun _ h => hm h⟩

theorem jet_bound : ∃ C > 0, ∀ x ∈ Icc a b, |H.j x| ≤ C := by
  obtain ⟨D,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn H.last
  exact ⟨|D|+1,by positivity,fun x hx => (Real.norm_eq_abs _).ge.trans
    ((hd x hx).trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one)))⟩

theorem width_le : ∃ D > 0, ∀ {n} {M : Mesh a b n}, H.graded M → ∀ i < n,
    M.width i ≤ D/(n:ℝ) := by
  obtain ⟨r,hr,hl⟩ := H.dens_min
  refine ⟨1/r,by positivity,?_⟩
  intro n M hg i hi
  have h := intervalIntegral.integral_mono_on (M.inc _ hi).le
    (intervalIntegrable_const (c := r)) (M.cell_ii hi H.dens_cont) (fun x hx =>
      hl x (M.subset hi hx))
  rw [hg i hi,intervalIntegral.integral_const,smul_eq_mul,← Mesh.width] at h
  rw [div_right_comm]
  exact (le_div_iff₀ hr).mpr h
end Branch

end Wits.Gaussian.Spline

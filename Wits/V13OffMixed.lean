/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffDeriv
public import Wits.V13OffProfile2

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

variable (H : Branch p a b)
def offCoeff (x : ℝ) :=
  (H.quad x*H.q x^2-H.w x*H.q x*H.linDD x)/H.ρ x^4/720
def approx (P : ℝ → ℝ) (x : ℝ) :=
  H.quad x*(H.T x-P x)^2-H.w x*(H.T x-P x)*H.lin x
def total (P : ℝ → ℝ) := ∫ x in Icc a b, H.approx P x
def errPrice (N : Mesh a b n) (P : ℝ → ℝ) (x : ℝ) :=
  H.quad x*((n:ℝ)^2*(H.T x-P x))^2 -
    H.w x*((n:ℝ)^2*(H.T x-P x))*H.profile N H.lin H.linDD x-H.offCoeff x

theorem off_cont : ContinuousOn H.offCoeff (Icc a b) :=
  (((H.quad_cont.mul (H.qc.pow 2)).sub ((H.wc.mul H.qc).mul H.lin_smooth.cont)).div
    (H.dens_cont.pow 4) (fun x hx => pow_ne_zero _ (H.dens_pos x hx).ne')).div_const _
theorem approx_cont {N : Mesh a b n} (hp : N.affine P) :
    ContinuousOn (H.approx P) (Icc a b) :=
  (H.quad_cont.mul ((H.cont.sub (N.continuous hp)).pow 2)).sub
    ((H.wc.mul (H.cont.sub (N.continuous hp))).mul
      (show ContinuousOn H.lin (Icc a b) from fun x hx => (H.lin_smooth.first x hx).continuousWithinAt))
theorem err_cont {N : Mesh a b n} (hp : N.affine P) :
    ContinuousOn (H.errPrice N P) (Icc a b) := by
  have hc : ContinuousOn (fun x => (n:ℝ)^2*(H.T x-P x)) (Icc a b) :=
    continuousOn_const.mul (H.cont.sub (N.continuous hp))
  exact ((H.quad_cont.mul (hc.pow 2)).sub
    ((H.wc.mul hc).mul (H.prof_cont N H.lin_smooth))).sub H.off_cont

theorem mixed_avg (x : ℝ) :
    avg (fun z => H.quad x*(res 1 (H.bend x) z)^2-
    H.w x*res 1 (H.bend x) z*res 1 (H.linDD x/H.ρ x^2) z-H.offCoeff x) = 0 := by
  let A := H.quad x*(H.bend x)^2-H.w x*H.bend x*(H.linDD x/H.ρ x^2)
  have he : (fun z => H.quad x*(res 1 (H.bend x) z)^2-
      H.w x*res 1 (H.bend x) z*res 1 (H.linDD x/H.ρ x^2) z-H.offCoeff x) =
      (fun z => A*(res 1 1 z)^2-H.offCoeff x) := by ext z;unfold res A;ring
  have hi : IntervalIntegrable (fun z => A*(res 1 1 z)^2)
      volume (-(1:ℝ)/2) (1/2) := by apply Continuous.intervalIntegrable;unfold res;fun_prop
  have ha : (∫ z in (-(1:ℝ)/2)..(1/2), res 1 1 z ^ 2) = 1/720 := by
    simpa using exact_quadratic 1 1 0 0
  rw [he,avg,intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const_mul,ha,intervalIntegral.integral_const,smul_eq_mul]
  unfold A bend offCoeff
  ring

variable {H}
theorem Zoom.mixed_zero (Z : H.Zoom M r x) (hp : ∀ n, H.projects (M n) (U n)) :
    Tendsto (fun n => avg (fun z => H.errPrice (M n) (U n) ((M n).atZ (r n) z))) atTop (𝓝 0) := by
  rw [← H.mixed_avg x]
  apply avg_limit (fun n => pull _ (Z.index n) (H.err_cont (hp n).2.1))
    (by apply Continuous.continuousOn; unfold res; fun_prop)
  intro k hk z hz t _ ht
  have Y := Z.sub hk
  have he := Y.residual (U := U ∘ k) (fun n => hp (k n)) hz ht
  have hf := Y.prof_limit H.lin_smooth hz ht
  exact (((Y.at_z H.quad_cont hz).mul (he.pow 2)).sub
    (((Y.at_z H.wc hz).mul he).mul hf)).sub (Y.at_z H.off_cont hz)

theorem mixed_small (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ i < L n,
      |avg (fun z => H.errPrice (M n) (U n) ((M n).atZ i z))| < c := by
  apply all_cells hl hg
  intro k i x _ Z
  have ht := (Z.mixed_zero (U := U ∘ k) (fun n => hp (k n))).abs
  rw [abs_zero] at ht
  exact ht.eventually_lt_const hc
end Branch
end Wits.Gaussian.Spline.Off

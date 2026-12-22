/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13C2Uniform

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

variable {G : Probe D} {V : ℕ → ℝ → ℝ}
def product (H G : Probe D) (f : ℝ → ℝ) (n : ℕ) (P Q : ℝ → ℝ) (x : ℝ) :=
  720*(D.w x*f x)*((n:ℝ)^2*(H.T x-P x))*((n:ℝ)^2*(G.T x-Q x))-
    D.w x*f x*H.q x*G.q x/D.ρ x^4

theorem coeff_c (H G : Probe D) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun x => D.w x*f x*H.q x*G.q x/D.ρ x^4) (Icc a b) :=
  (((D.wc.mul hf).mul H.smooth.cont).mul G.smooth.cont).div (D.dens_cont.pow 4)
    (fun x hx => pow_ne_zero _ (D.dens_pos x hx).ne')

theorem product_c (H G : Probe D) {N : Mesh a b n} {Q : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hp : N.affine P) (hq : N.affine Q) :
    ContinuousOn (H.product G f n P Q) (Icc a b) :=
  (((continuousOn_const.mul (D.wc.mul hf)).mul
    (continuousOn_const.mul (H.cont.sub (N.continuous hp)))).mul
    (continuousOn_const.mul (G.cont.sub (N.continuous hq)))).sub (H.coeff_c G hf)

theorem moment_avg (H G : Probe D) (f : ℝ → ℝ) (x : ℝ) :
    avg (fun z => 720*(D.w x*f x)*res 1 (H.bend x) z*res 1 (G.bend x) z-
      D.w x*f x*H.q x*G.q x/D.ρ x^4) = 0 := by
  let c := D.w x*f x*H.q x*G.q x/D.ρ x^4
  have he : (fun z => 720*(D.w x*f x)*res 1 (H.bend x) z*res 1 (G.bend x) z-
      D.w x*f x*H.q x*G.q x/D.ρ x^4) = (fun z => 720*c*(res 1 1 z)^2-c) := by
    ext z;unfold c res bend;ring
  have hi : IntervalIntegrable (fun z => 720*c*(res 1 1 z)^2)
      volume (-(1:ℝ)/2) (1/2) := by apply Continuous.intervalIntegrable;unfold res;fun_prop
  have ha : (∫ z in (-(1:ℝ)/2)..(1/2), res 1 1 z ^ 2) = 1/720 := by
    simpa using exact_quadratic 1 1 0 0
  rw [he,avg,intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const_mul,ha,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem average_zero (Z : D.Zoom M r x)
    (hp : ∀ n, H.projects (M n) (U n)) (hq : ∀ n, G.projects (M n) (V n))
    (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => avg (fun z => H.product G f (L n) (U n) (V n) ((M n).atZ (r n) z)))
      atTop (𝓝 0) := by
  rw [← H.moment_avg G f x]
  apply avg_limit (fun n => pull _ (Z.index n) (H.product_c G hf (hp n).2.1 (hq n).2.1))
    (by apply Continuous.continuousOn; unfold res; fun_prop)
  intro k hk z hz t _ ht
  have Y := Z.sub hk
  have hu := Zoom.residual Y (U := U ∘ k) (fun n => hp (k n)) hz ht
  have hv := Zoom.residual Y (U := V ∘ k) (fun n => hq (k n)) hz ht
  exact ((((Y.at_z (D.wc.mul hf) hz).const_mul 720).mul hu).mul hv).sub (Y.at_z (H.coeff_c G hf) hz)

theorem product_bound (hl : Tendsto L atTop atTop) (hg : ∀ n, D.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) (hq : ∀ n, G.projects (M n) (V n))
    (hf : ContinuousOn f (Icc a b)) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ i < L n,
    |avg (fun z => H.product G f (L n) (U n) (V n) ((M n).atZ i z))| < c := by
  apply all_cells hl hg
  intro k i x _ Z
  have hh := (average_zero Z (U := U ∘ k) (V := V ∘ k) (fun n => hp (k n))
      (fun n => hq (k n)) hf).abs
  rw [abs_zero] at hh
  exact hh.eventually_lt_const hc

theorem bilinear (hl : Tendsto L atTop atTop) (hg : ∀ n, D.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) (hq : ∀ n, G.projects (M n) (V n))
    (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => 720*(L n:ℝ)^4*
      ∫ x in Icc a b, D.w x*f x*(H.T x-U n x)*(G.T x-V n x)) atTop
      (𝓝 (∫ x in Icc a b, D.w x*f x*H.q x*G.q x/D.ρ x^4)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd := sub_pos.mpr D.ab
  filter_upwards [product_bound hl hg hp hq hf (div_pos (half_pos hε) hd)] with n hn
  have hi := (((D.wc.fun_mul hf).fun_mul (H.cont.fun_sub ((M n).continuous (hp n).2.1))).fun_mul
    (G.cont.fun_sub ((M n).continuous (hq n).2.1))).integrableOn_compact (μ := volume) isCompact_Icc
  have h := sum_small (M := M n) (H.product_c G hf (hp n).2.1 (hq n).2.1) hn
  have he : H.product G f (L n) (U n) (V n) = fun x =>
      720*(L n:ℝ)^4*(D.w x*f x*(H.T x-U n x)*(G.T x-V n x)) -
      D.w x*f x*H.q x*G.q x/D.ρ x^4 := by ext x;unfold product;ring
  rw [he,integral_sub (hi.const_mul _) ((H.coeff_c G hf).integrableOn_compact isCompact_Icc),
    integral_const_mul,mul_div_cancel₀ _ hd.ne'] at h
  rw [Real.dist_eq]
  exact h.trans_lt (half_lt_self hε)
end Probe
end Wits.Gaussian.Spline.Off

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffInterp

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

def price (H : Branch p a b) (n : ℕ) (P : ℝ → ℝ) (x : ℝ) :=
  H.w x*((n:ℝ)^2*(H.T x-P x))^2 - H.coeff x
theorem price_cont (H : Branch p a b) {M : Mesh a b n} (hp : M.affine P) :
    ContinuousOn (H.price n P) (Icc a b) :=
  (H.wc.mul ((continuousOn_const.mul (H.cont.sub (M.continuous hp))).pow 2)).sub H.cc

theorem price_avg (H : Branch p a b) (x : ℝ) :
    avg (fun z => H.w x*(res 1 (H.bend x) z)^2-H.coeff x) = 0 := by
  have hi : IntervalIntegrable (fun z => H.w x*(res 1 (H.bend x) z)^2)
      volume (-(1:ℝ)/2) (1/2) := by apply Continuous.intervalIntegrable;unfold res;fun_prop
  have he : (∫ z in (-(1:ℝ)/2)..(1/2), res 1 (H.bend x) z ^ 2) = (H.bend x)^2/720 := by
    simpa using exact_quadratic 1 (H.bend x) 0 0
  rw [avg,intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const_mul,he,intervalIntegral.integral_const,smul_eq_mul]
  unfold bend coeff
  rw [div_pow,← pow_mul,show (2*2:ℕ) = 4 by decide]
  ring

theorem Zoom.cell_zero (Z : H.Zoom M r x) (hp : ∀ n, H.projects (M n) (U n)) :
    Tendsto (fun n => avg (fun z => H.price (L n) (U n) ((M n).atZ (r n) z))) atTop (𝓝 0) := by
  rw [← H.price_avg x]
  apply avg_limit (fun n => pull _ (Z.index n) (H.price_cont (hp n).2.1))
    (by apply Continuous.continuousOn; unfold res; fun_prop)
  intro k hk z hz t _ ht
  have Y := Z.sub hk
  have he := Y.residual (U := U ∘ k) (fun n => hp (k n)) hz ht
  exact ((Y.at_z H.wc hz).mul (he.pow 2)).sub (Y.at_z H.cc hz)

theorem price_small (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ i < L n,
      |avg (fun z => H.price (L n) (U n) ((M n).atZ i z))| < c := by
  apply all_cells hl hg
  intro k i x _ Z
  have ht := (Z.cell_zero (U := U ∘ k) (fun n => hp (k n))).abs
  rw [abs_zero] at ht
  exact ht.eventually_lt_const hc

theorem sum_small {M : Mesh a b n} (hf : ContinuousOn f (Icc a b))
    (h : ∀ i < n, |avg (fun z => f (M.atZ i z))| < c) :
    |∫ x in Icc a b, f x| ≤ (b-a)*c := by
  rw [M.total_int hf,← M.widths,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [M.unit_int hi',abs_mul,abs_of_pos (M.positive hi')]
  exact mul_le_mul_of_nonneg_left (h _ hi').le (M.positive hi').le

theorem projected_limit (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) :
    Tendsto (fun n => (L n:ℝ)^4*H.normErr (U n)) atTop (𝓝 (∫ x in Icc a b, H.coeff x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd := sub_pos.mpr H.ab
  filter_upwards [price_small hl hg hp (div_pos (half_pos hε) hd)] with n hn
  have hi := (H.wc.fun_mul ((H.cont.fun_sub ((M n).continuous (hp n).2.1)).fun_pow 2)).integrableOn_compact
    (μ := volume) isCompact_Icc
  have h := sum_small (M := M n) (H.price_cont (hp n).2.1) hn
  have he : H.price (L n) (U n) = fun x =>
      (L n:ℝ)^4*(H.w x*(H.T x-U n x)^2) - H.coeff x := by
    ext x;unfold price;ring
  rw [he,integral_sub (hi.const_mul _) (H.cc.integrableOn_compact isCompact_Icc),
    integral_const_mul,mul_div_cancel₀ _ hd.ne'] at h
  rw [Real.dist_eq]
  exact h.trans_lt (half_lt_self hε)
end Branch

end Wits.Gaussian.Spline.Off

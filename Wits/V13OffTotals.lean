/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffMixed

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

theorem adjusted_integral {N : Mesh a b n} (hp : H.projects N P) :
    (∫ x in Icc a b, H.errPrice N P x) =
    (n:ℝ)^4*H.total P-(∫ x in Icc a b, H.offCoeff x) := by
  let V := fun x => (n:ℝ)^4*N.line H.lin x-(n:ℝ)^2*N.line (H.tilt H.linDD) x
  have ha : N.affine V := by
    intro i hi t ht
    unfold V
    rw [N.line_cell _ hi ht,N.line_cell _ hi ht,N.line_node _ hi.le,N.line_node _ hi.le,
        N.line_node _ hi,N.line_node _ hi]
    unfold blend
    ring
  have hi := (H.approx_cont hp.2.1).integrableOn_compact (μ := volume) isCompact_Icc
  have hj := ((H.wc.fun_mul (H.cont.fun_sub (N.continuous hp.2.1))).fun_mul
    (N.continuous ha)).integrableOn_compact (μ := volume) isCompact_Icc
  have he : H.errPrice N P = fun x => (n:ℝ)^4*H.approx P x+
      H.w x*(H.T x-P x)*V x-H.offCoeff x := by
    ext x
    unfold errPrice approx V profile
    ring
  have hsum : IntegrableOn (fun x => (n:ℝ)^4*H.approx P x+H.w x*(H.T x-P x)*V x)
      (Icc a b) volume := (hi.const_mul _).fun_add hj
  rw [he,integral_sub hsum (H.off_cont.integrableOn_compact isCompact_Icc),
    integral_add (hi.const_mul _) hj,H.normal hp ha,add_zero,integral_const_mul,total]

theorem total_limit (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) :
    Tendsto (fun n => (L n:ℝ)^4*H.total (U n)) atTop (𝓝 (∫ x in Icc a b, H.offCoeff x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd := sub_pos.mpr H.ab
  filter_upwards [mixed_small hl hg hp (div_pos (half_pos hε) hd)] with n hn
  have h := sum_small (M := M n) (H.err_cont (hp n).2.1) hn
  rw [adjusted_integral (hp n),mul_div_cancel₀ _ hd.ne'] at h
  rw [Real.dist_eq]
  exact h.trans_lt (half_lt_self hε)
end Branch
end Wits.Gaussian.Spline.Off

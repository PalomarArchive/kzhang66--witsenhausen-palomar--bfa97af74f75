/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffData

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

theorem add_affine {V : ℝ → ℝ} (hp : M.affine P) (hv : M.affine V) (t : ℝ) :
    M.affine (fun x => P x-t*V x) := by
  intro i hi s hs
  dsimp only
  rw [hp i hi s hs,hv i hi s hs]
  unfold blend
  ring

theorem zero_linear {A B : ℝ} (h : ∀ t : ℝ, 0 ≤ 2*t*A+t^2*B) : A = 0 := by
  have hl : IsLocalMin (fun t : ℝ => 2*t*A+t^2*B) 0 := by
    filter_upwards with t
    simpa only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] using h t
  have hd : HasDerivAt (fun t : ℝ => 2*t*A+t^2*B) (2*A) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const A).fun_add
      (((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const B))
  exact (mul_eq_zero.mp (hl.hasDerivAt_eq_zero hd)).resolve_left (by norm_num)

theorem normal (hp : H.projects M P) {V : ℝ → ℝ} (hv : M.affine V) :
    (∫ x in Icc a b, H.w x*(H.T x-P x)*V x) = 0 := by
  have h := H.cont.fun_sub (M.continuous hp.2.1)
  have h1 := (H.wc.fun_mul (h.fun_pow 2)).integrableOn_compact (μ := volume) isCompact_Icc
  have h2 := ((H.wc.fun_mul h).fun_mul (M.continuous hv)).integrableOn_compact (μ := volume) isCompact_Icc
  have h3 := (H.wc.fun_mul ((M.continuous hv).fun_pow 2)).integrableOn_compact (μ := volume) isCompact_Icc
  apply zero_linear (B := ∫ x in Icc a b, H.w x*V x^2)
  intro t
  have hm := hp.2.2 _ (add_affine hp.2.1 hv t)
  unfold normErr at hm
  have he : (fun x => H.w x*(H.T x-(P x-t*V x))^2) =
      fun x => H.w x*(H.T x-P x)^2 +
        (2*t*(H.w x*(H.T x-P x)*V x) + t^2*(H.w x*V x^2)) := by
    ext x;ring
  have h4 : IntegrableOn (fun x => 2*t*(H.w x*(H.T x-P x)*V x) + t^2*(H.w x*V x^2))
      (Icc a b) volume := (h2.const_mul (2*t)).fun_add (h3.const_mul (t^2))
  rw [he,integral_add h1 h4,
    integral_add (h2.const_mul (2*t)) (h3.const_mul (t^2)),integral_const_mul,integral_const_mul] at hm
  exact (le_add_iff_nonneg_right _).mp hm
end Branch

end Wits.Gaussian.Spline.Off

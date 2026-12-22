/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObservationTable
public import Wits.Moments

@[expose] public section
/- Appendix C. Derivative of the conditional risk in noise coordinates.
   The derivative is taken on the Gaussian kernel, using Smoothing. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.Cutoff
open Search
set_option maxHeartbeats 1050000
def M (m s z : ℝ) := 2*W m s z + |z| * W m s z^2
def H (K m s : ℝ) := 1+2*K*m+∫ z, M m s z ∂noise

theorem M_integrable (m s : ℝ) : Integrable (M m s) noise := by
  have hi (i : ℕ) : Integrable (fun z : ℝ => |z|^i) noise := by
    simpa only [abs_pow] using (Transfer.noise_int i).abs
  let c := 3*m+2*s+2
  apply ((((hi 3).const_mul 4).add ((hi 2).const_mul (4*c))).add
    (((hi 1).const_mul (4+c^2)).add (integrable_const (2*c)))).congr
  refine .of_forall fun z => ?_
  simp only [Pi.add_apply,c,M,W]
  ring

theorem M_nn {m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) (z : ℝ) : 0 ≤ M m s z := by
  unfold M W;positivity

theorem H_enough {K m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) :
    1+2*K*m ≤ H K m s := le_add_of_nonneg_right (integral_nonneg (M_nn hm hs))

theorem H_one {K m s : ℝ} (hk : 0 ≤ K) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    1 ≤ H K m s := (le_add_of_nonneg_right (by positivity)).trans (H_enough hm hs)

theorem formula_risk {g : ℝ → ℝ} {s : ℝ} (hc : Continuous g) (hs : 0 ≤ s)
    (hg : ∀ y, |g y| ≤ 2*|y|+2*s) (v : ℝ) :
    HasDerivAt (R g) (∫ z, 2*(v-g (v+z))+z*(v-g (v+z))^2 ∂noise) v := by
  have hh := risk_derivative hc (show 0 ≤ 2*s by positivity) hg v
  let f := fun y => 2*(v-g y)+(y-v)*(v-g y)^2
  have h1 := Transfer.shift v (show Measurable f by unfold f; fun_prop)
  simp only [f,add_sub_cancel_left] at h1
  rw [h1]
  convert hh using 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  dsimp only
  rw [normalize,riskD,show Gaussian.W y v = Gaussian.W v y by unfold Gaussian.W; rw [sub_sq_comm]]
  ring

theorem derivative_cap {m s v : ℝ} (hs : 0 ≤ s) (hv : |v| ≤ m/2) {g : ℝ → ℝ}
    (hc : Continuous g) (hg : ∀ y, |g y| ≤ 2*|y|+2*s) :
    |deriv (R g) v| ≤ ∫ z, M m s z ∂noise := by
  rw [(formula_risk hc hs hg v).deriv]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_of_nonneg (.of_forall (fun _ => abs_nonneg _)) (M_integrable m s)
  refine .of_forall fun z => ?_
  have h := (global_residual hv (d := g) (s := s)
    (fun y => (hg y).trans (le_add_of_nonneg_right zero_le_one)) z).1
  have hp := pow_le_pow_left₀ (abs_nonneg _) h 2
  simp only [sq_abs] at hp
  unfold M
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg (v-g (v+z)))]
  exact add_le_add (mul_le_mul_of_nonneg_left h (by norm_num))
    (mul_le_mul_of_nonneg_left hp (abs_nonneg _))

theorem risk_lip {m s v w : ℝ} (hs : 0 ≤ s) (hv : |v| ≤ m/2) (hw : |w| ≤ m/2)
    {g : ℝ → ℝ} (hc : Continuous g) (hg : ∀ y, |g y| ≤ 2*|y|+2*s) :
    |R g v-R g w| ≤ (∫ z, M m s z ∂noise) * |v-w| :=
  mv (fun u => (formula_risk hc hs hg u).differentiableAt.hasDerivAt)
    (fun _ h => derivative_cap hs h hc hg) hv hw

theorem row_signal {K m s x v w : ℝ} (hk : 0 ≤ K) (hm : 0 ≤ m) (hs : 0 ≤ s)
    (hx : |x| ≤ m/8) (hv : |v| ≤ m/2) (hw : |w| ≤ m/2)
    {g : ℝ → ℝ} (hc : Continuous g) (hg : ∀ y, |g y| ≤ 2*|y|+2*s) :
    |row K (R g) x v-row K (R g) x w| ≤ H K m s*|v-w| := by
  have hb : |v+w-2*x| ≤ 2*m := by
    linarith [abs_sub (v+w) (2*x),abs_add_le v w,show |2*x| = 2*|x| by rw [abs_mul];norm_num]
  have he : K*(v-x)^2-K*(w-x)^2 = K*(v+w-2*x)*(v-w) := by ring
  rw [row,row,add_sub_add_comm,he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hk,H,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))
    (risk_lip hs hv hw hc hg)

theorem row_state {K m s x y v : ℝ} (hk : 0 ≤ K) (hm : 0 ≤ m) (hs : 0 ≤ s)
    (hx : |x| ≤ m/8) (hy : |y| ≤ m/8) (hv : |v| ≤ m/2) (g : ℝ → ℝ) :
    |row K (R g) x v-row K (R g) y v| ≤ H K m s*|x-y| := by
  have hb : |x+y-2*v| ≤ 2*m := by
    linarith [abs_sub (x+y) (2*v),abs_add_le x y,show |2*v| = 2*|v| by rw [abs_mul];norm_num]
  have he : K*(v-x)^2-K*(v-y)^2 = K*(x+y-2*v)*(x-y) := by ring
  rw [row,row,add_sub_add_right_eq_sub,he,abs_mul,abs_mul,abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_right ((show K*|x+y-2*v| ≤ 1+2*K*m by nlinarith).trans
    (H_enough hm hs)) (abs_nonneg _)
end Wits.Gaussian.Cutoff

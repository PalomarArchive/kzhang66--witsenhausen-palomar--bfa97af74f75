/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OutsideWindow

@[expose] public section
/- Appendix C, lines 1092–1105. Use any shift t in (0,1] with
   eta ≤ t². The nearly minimizing signal may jump. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Cutoff
set_option maxHeartbeats 1200000
variable (p : Parameters)

theorem shift_cap {m q : ℕ} (hc : p.Checks q m) {t x : ℝ} (ht : t ≤ 1)
    (hx : |x| ≤ (m:ℝ)/8+t) (r : Bits) : |p.T r x| ≤ (m:ℝ)/2 := by
  have hd : 0 < p.D := p.family.hd
  linarith [p.decoded_bound r x,hc.large,p.hs]

theorem grid_cap {m q : ℕ} (hc : p.Checks q m) {r v S h}
    (he : p.Evaluation q m r v S h) {x : ℝ} (hx : |x| ≤ (m:ℝ)/8) :
    |S x| ≤ (m:ℝ)/2 := by
  have hd : 1/p.k ≤ p.D := by
    unfold D
    exact div_le_div_of_nonneg_right (by linarith [p.hs]) p.hk.le
  linarith [he.sig x,hc.large,p.hs]

theorem T_mono (r : Bits) : Monotone (p.T r) :=
  mono_choice p.Kpos fun x => (p.signal_last r x).1

theorem shift_loss {m q : ℕ} {r v S h} (he : p.Evaluation q m r v S h)
    {t x : ℝ} (ht : 0 < t) (ht' : η q ≤ t^2)
    (hx : |x| ≤ (m:ℝ)/8) (hu : x ∉ range p.x) :
    |S x-p.T r x| ≤ window (p.T r) ((m:ℝ)/8) t x + t/(2*p.k^2) := by
  have hg := he.gap x hx (fun j _ hj => hu ⟨j,hj.symm⟩)
  have hh : p.gap r x (S x) ≤ t^2 := hg.trans (by unfold tau;linarith [eta_pos q])
  have hk := p.Kpos
  rw [window,indicator_of_mem (show x ∈ Icc (-((m:ℝ)/8)) ((m:ℝ)/8) from abs_le.mp hx)]
  apply (shift_bound hk ht (fun x => (p.signal_last r x).1) x (S x)).trans
  apply add_le_add le_rfl
  change p.gap r x (S x)/(2*p.k^2*t) ≤ _
  apply (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ 2*p.k^2*t)).trans
  exact le_of_eq (by field_simp)

def multiplier (m : ℝ) := (1+2*(m+2*p.σ)^4)*m

theorem multiplier_nn {m : ℝ} (hm : 0 ≤ m) : 0 ≤ p.multiplier m := by
  unfold multiplier
  positivity

theorem joint_local {x y m A t a : ℝ} (hm : 0 ≤ m) (ha : |x| ≤ a)
    (hx : |x| ≤ m) (hy : |y| ≤ 2*t + A^2 * |x|) :
    x^2+y^2 ≤ (1+2*A^4)*m*a+8*t^2 := by
  have h1 : x^2 ≤ m * |x| := by
    simpa [← sq, sq_abs] using mul_le_mul_of_nonneg_right hx (abs_nonneg x)
  have h2 := Uniform.local_mse hy hx
  have h3 := mul_le_mul_of_nonneg_left ha (show 0 ≤ (1+2*A^4)*m by positivity)
  linarith

theorem observation_match {m q : ℕ} {r v S h} (he : p.Evaluation q m r v S h)
    (hf : p.F r = p.optimum) {t : ℝ} (ht : tau q ≤ t) {u v' z : ℝ}
    (hu : |u| ≤ (m:ℝ)/2) (hv : |v'| ≤ (m:ℝ)/2) (hz : |z| ≤ (m:ℝ)/2) :
    |h (u+z)-p.d r (v'+z)| ≤ 2*t+((m:ℝ)+2*p.σ)^2*|u-v'| := by
  have hu' : |u+z| ≤ (m:ℝ) := by linarith [abs_add_le u z]
  have hv' : |v'+z| ≤ (m:ℝ) := by linarith [abs_add_le v' z]
  apply (abs_sub_le _ (p.d r (u+z)) _).trans
  refine add_le_add ((he.receiver.uniform _ hu').trans ?_) ?_
  · apply mul_le_mul_of_nonneg_left _ zero_le_two
    unfold precision
    exact (div_le_self (tau_pos _).le (by linarith [p.hs,Nat.cast_nonneg (α := ℝ) m])).trans ht
  simpa only [add_sub_add_right_eq_sub] using p.optimal_lip hf hu' hv'

theorem inside_loss {m q : ℕ} (hc : p.Checks q m) {r v S h}
    (he : p.Evaluation q m r v S h) (hf : p.F r = p.optimum)
    {t x z : ℝ} (ht : 0 < t) (hs : t ≤ 1) (ht' : η q ≤ t^2) (hu : x ∉ range p.x)
    (hx : |x| ≤ (m:ℝ)/8) (hz : |z| ≤ (m:ℝ)/2) :
    loss2 S h (p.T r) (p.d r) (x,z) ≤ p.multiplier m *
      (window (p.T r) ((m:ℝ)/8) t x + t/(2*p.k^2))+8*t^2 := by
  have h1 := p.grid_cap hc he hx
  have h2 := p.shift_cap hc hs (show |x| ≤ (m:ℝ)/8+t by linarith) r
  have h3 : tau q ≤ t := by unfold tau; nlinarith
  exact joint_local (Nat.cast_nonneg _) (p.shift_loss he ht ht' hx hu)
    (by linarith [abs_sub (S x) (p.T r x)]) (p.observation_match he hf h3 h1 h2 hz)
end Wits.Gaussian.Parameters

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteGate
public import Wits.RemoteCompare

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
def replace (T : ℝ → ℝ) (r v x : ℝ) := if r ≤ x then v else T x

theorem replace_meas {T : ℝ → ℝ} (hm : Measurable T) (r v : ℝ) :
    Measurable (replace T r v) := by
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const hm

theorem replace_bound {T : ℝ → ℝ} {s v y r : ℝ} (hs : 0 < s)
    (h : ∀ x, |T x| ≤ 2*|x|+2*s) (hv : |v| ≤ 2*r) (u : ℝ) :
    |replace T y v u| ≤ 2*|u|+2*s+2*r := by
  unfold replace
  split <;> linarith [h u,abs_nonneg v,abs_nonneg u]

theorem four_sq (x y z w : ℝ) :
    (x+y+z+w)^2 ≤ 4*(x^2+y^2+z^2+w^2) := by
  linarith [sq_nonneg (x-y),sq_nonneg (z-w),sq_nonneg (x+y-(z+w))]

def charge (p : Parameters) := 1024*(1+p.σ^2+(rate p)⁻¹)

theorem charge_pos (p : Parameters) : 0 < charge p := by
  have := rate_pos p;unfold charge;positivity

theorem large_input {p : Parameters} {T h : ℝ → ℝ} {b r t x z : ℝ}
    (hp : Policy p T h) (hk : p.k ≤ 0.21) (hg : Design (rate p) b t) (hr : 0 ≤ r)
    (he : t*r^2 ≤ rate p*x^2 + z^2) :
    let v := target (rate p)*r
    p.energy (replace T r v) (replace h (b*r) v) (x,z)+award r x ≤ charge p*size x z := by
  intro v
  obtain ⟨_,_,ha,ha',_⟩ := constants hg
  have hv : |v| ≤ 2*r := by
    rw [abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ target (rate p)) hr)]
    exact mul_le_mul_of_nonneg_right ha'.le hr
  let u := replace T r v x
  let y := replace h (b*r) v (u+z)
  have hu : |u| ≤ 2*|x|+2*p.σ+2*r := replace_bound p.hs hp.sig hv _
  have hy : |y| ≤ 2*|u+z|+2*p.σ+2*r := replace_bound p.hs hp.recv hv _
  have h1 := pow_le_pow_left₀ (abs_nonneg (u-x))
    (show |u-x| ≤ 3*|x|+2*p.σ+2*r+0 by linarith [abs_sub u x]) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg (u-y))
    (show |u-y| ≤ 6*|x|+8*p.σ+8*r+2*|z| by linarith [abs_sub u y,abs_add_le u z]) 2
  have h3 := four_sq (3*|x|) (2*p.σ) (2*r) 0
  have h4 := four_sq (6*|x|) (8*p.σ) (8*r) (2*|z|)
  rw [sq_abs] at h1 h2
  simp only [mul_pow,sq_abs] at h3 h4
  have hk1 : p.k^2 ≤ 1 := by nlinarith [p.hk]
  have hr1 : r^2 ≤ x^2+(rate p)⁻¹*z^2 := by
    have hd := rate_pos p
    apply le_of_mul_le_mul_left _ hd
    rw [mul_add,← mul_assoc _ (rate p)⁻¹,mul_inv_cancel₀ hd.ne',one_mul]
    exact (mul_le_mul_of_nonneg_right hg.extra.le (sq_nonneg r)).trans he
  change p.k^2*(u-x)^2 + (u-y)^2 + award r x ≤ _
  have hd := rate_pos p
  unfold charge size
  linarith only [mul_le_mul_of_nonneg_right hk1 (sq_nonneg (u-x)),h1,h2,h3,h4,hr1,(award_range r x).2,
    sq_nonneg x,sq_nonneg r,sq_nonneg z,sq_nonneg p.σ,
    show 0 ≤ (rate p)⁻¹*(1+x^2) by positivity,
    show 0 ≤ (rate p)⁻¹*z^2 by positivity,
    show 0 ≤ p.σ^2*(x^2+z^2) by positivity]

theorem pay_large (p : Parameters) {w r t x z : ℝ} (hw : 0 < w)
    (he : t*r^2 ≤ rate p*x^2+z^2) :
    charge p * size x z ≤ Real.exp (-(w*t)*r^2/2) * (charge p * budget p w (x,z)) := by
  have ht : 1 ≤ Real.exp (-(w*t)*r^2/2) * Real.exp (w*(rate p*x^2+z^2)/2) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left he hw.le]
  have := le_mul_of_one_le_right (mul_nonneg (charge_pos p).le (by unfold size;positivity : 0 ≤ size x z)) ht
  exact this.trans_eq (by simp only [budget];ring)
end Wits.Gaussian.Remote

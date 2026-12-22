/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineCompact

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search
variable {p : Parameters} {r s : Bits} {x u v A α : ℝ} {K : Set ℝ}

/-- The derivative lower bound is needed only on the segment, not globally. -/
theorem displaced_row (p : Parameters) (s : Bits) (x u v A : ℝ)
    (hu : Opt (p.k^2) (R (p.d s)) x u)
    (hj : ∀ t ∈ Icc (0:ℝ) 1, A ≤ dens p x * p.k^2 * Fine.jac p s (u+t*(v-u))) :
    A*(v-u)^2 ≤ dens p x*p.gap s x v := by
  let q := v-u
  let w := fun t => u+t*q
  let f := fun t => dens p x * row (p.k^2) (R (p.d s)) x (w t) - A*q^2*t^2
  let df := fun t => 2*(dens p x*p.k^2*(Fine.state p s (w t)-x)*q - A*q^2*t)
  have dw (t) : HasDerivAt w q t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const q).const_add u)
  have dF (t) : HasDerivAt f (df t) t := by
    convert (((row_D p s x _).comp t (dw t)).const_mul (dens p x)).sub
      (((hasDerivAt_id' t).pow 2).const_mul (A*q^2)) using 1
    · rfl
    unfold df
    ring
  have hf := continuous_iff_continuousAt.mpr (fun t => (dF t).continuousAt)
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope f df zero_lt_one hf.continuousOn (fun t _ => dF t)
  have dY (t) : HasDerivAt (fun t => Fine.state p s (w t)) (Fine.jac p s (w t)*q) t :=
    (state_D p s _).comp t (dw t)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun t => Fine.state p s (w t))
    (fun t => Fine.jac p s (w t)*q) ht.1
    (continuous_iff_continuousAt.mpr (fun t => (dY t).continuousAt)).continuousOn (fun t _ => dY t)
  have hw0 : w 0 = u := by simp [w]
  have hw1 : w 1 = v := by simp [w,q]
  have hj' : A ≤ dens p x * p.k^2 * Fine.jac p s (w z) := hj z ⟨hz.1.le,hz.2.le.trans ht.2.le⟩
  rw [sub_zero,hw0,state_at p s hu,eq_div_iff ht.1.ne'] at he
  have h0 : 0 ≤ df t := by
    unfold df
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_right hj' (mul_nonneg ht.1.le (sq_nonneg q))]
  rw [hd,sub_zero,div_one] at h0
  simp only [f,hw0,hw1,one_pow,mul_one,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at h0
  have heq := le_antisymm (hu (p.T s x)) ((p.signal_last s x).1 u)
  rw [heq] at h0
  change _ ≤ dens p x*(row (p.k^2) (R (p.d s)) x v - row (p.k^2) (R (p.d s)) x (p.T s x))
  unfold q at h0
  linarith only [h0]

end Wits.Gaussian.V14

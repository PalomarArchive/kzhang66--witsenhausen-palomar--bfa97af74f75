/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineSlope

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}

theorem quadratic_gap (p : Parameters) (s : Bits) (x v : ℝ) (hm : 0 < m)
    (hj : ∀ t ∈ Icc (0:ℝ) 1, m*jac p s (v+t*(m*(x-state p s v))) ≤ 1) :
    p.k^2*m*(x-state p s v)^2 ≤ p.gap s x v := by
  let q := m*(x-state p s v)
  let w := fun t => v+t*q
  let f := fun t => row (p.k^2) (R (p.d s)) x (w t) -
    (2*p.k^2*(state p s v-x)*q*t+p.k^2/m*q^2*t^2)
  let df := fun t => 2*p.k^2*((state p s (w t)-state p s v)*q - t*q^2/m)
  have dw (t) : HasDerivAt w q t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const q).const_add v)
  have dF (t) : HasDerivAt f (df t) t := by
    have hd := hasDerivAt_id' t
    convert ((row_D p s x _).comp t (dw t)).sub ((hd.const_mul
      (2*p.k^2*(state p s v-x)*q)).add ((hd.pow 2).const_mul (p.k^2/m*q^2))) using 1
    · rfl
    unfold df;ring
  have hf := continuous_iff_continuousAt.mpr (fun t => (dF t).continuousAt)
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope f df zero_lt_one hf.continuousOn
    (fun t _ => dF t)
  have dY (t) : HasDerivAt (fun t => state p s (w t)) (jac p s (w t)*q) t :=
    (state_D p s _).comp t (dw t)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun t => state p s (w t))
    (fun t => jac p s (w t)*q) ht.1
    (continuous_iff_continuousAt.mpr (fun t => (dY t).continuousAt)).continuousOn (fun t _ => dY t)
  have hw0 : w 0 = v := by simp [w]
  have hw1 : w 1 = v+q := by simp [w]
  have hj' : m*jac p s (w u) ≤ 1 := hj u ⟨hu.1.le,hu.2.le.trans ht.2.le⟩
  rw [sub_zero,hw0,eq_div_iff ht.1.ne'] at he
  have h0 : df t ≤ 0 := by
    unfold df
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    rw [← he]
    apply sub_nonpos.mpr
    rw [le_div_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_right hj' (mul_nonneg ht.1.le (sq_nonneg q))]
  rw [hd,sub_zero,div_one] at h0
  simp only [f,hw0,hw1,one_pow,mul_one,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_zero] at h0
  have heq : 2*p.k^2*(state p s v-x)*q + p.k^2/m*q^2 = -(p.k^2*m*(x-state p s v)^2) := by
    unfold q;field_simp;ring
  change _ ≤ row (p.k^2) (R (p.d s)) x v - row (p.k^2) (R (p.d s)) x (p.T s x)
  linarith only [h0,heq,(p.signal_last s x).1 (v+q)]

end Wits.Gaussian.Fine

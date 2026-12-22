/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackStart
public import Wits.V13PackStep

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

theorem accumulate (hd : 0 < d) (ha : Apart P d) (hh : 0 < h)
    (hc : 0 ≤ c) (s : ℝ) (n : ℕ) (r : ℝ) (hr : r^2 = n*s^2) :
    Ordered P d c h r (2*d*h+3*n*fine c s h) := by
  induction n generalizing r with
  | zero =>
    have hr0 : r = 0 := by norm_num at hr;exact hr
    intro x y he
    simpa only [hr0,heat_zero,Nat.cast_zero,mul_zero,zero_mul,add_zero] using start hd hh.le he c
  | succ n ih =>
    let b := √(n:ℝ)*s
    have hb : b^2 = n*s^2 := by unfold b;rw [mul_pow,Real.sq_sqrt (by positivity)]
    have ho := ih b hb
    have hk : 0 ≤ 2*d*h+3*n*fine c s h := by unfold fine;positivity
    have he : r^2 = s^2+b^2 := by rw [hr,hb,Nat.cast_succ];ring
    rw [Nat.cast_succ,show 2*d*h+3*((n:ℝ)+1)*fine c s h =
      2*d*h+3*n*fine c s h+3*fine c s h by ring]
    exact propagate hd ha hh hc hk ho he

theorem refine_limit (hd : 0 < d) (ha : Apart P d) (hh : 0 < h)
    (hc : 0 ≤ c) (r : ℝ) : Ordered P d c h r (2*d*h) := by
  intro x y hr
  by_contra! bad
  let e := heat (grid d) c r y - (heat P c r x + 2*d*h)
  have he : 0 < e := sub_pos.mpr bad
  obtain ⟨n,hn⟩ := exists_nat_gt (3*c*r^4/h^4/e)
  have hn' : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let s := r/√(n:ℝ)
  have hs : s^2 = r^2/n := by unfold s;rw [div_pow,Real.sq_sqrt hn'.le]
  have hm : r^2 = n*s^2 := by rw [hs,mul_div_cancel₀ _ hn'.ne']
  have ht := accumulate hd ha hh hc s n r hm x y hr
  have hsmall : 3*n*fine c s h < e := by
    rw [fine,show s^4 = (s^2)^2 by ring,hs]
    rw [show 3*(n:ℝ)*(c*(r^2/n)^2/h^4) = 3*c*r^4/h^4/n by field_simp]
    exact (div_lt_iff₀ hn').mpr (by linarith only [(div_lt_iff₀ he).mp hn])
  unfold e at hsmall
  linarith

theorem dominate (hd : 0 < d) (ha : Apart P d) (hc : 0 ≤ c)
    (r : ℝ) (hx : ∀ v ∈ P, infDist y (grid d) ≤ |x-v|) :
    heat (grid d) c r y ≤ heat P c r x := by
  by_contra! hbad
  let h := (heat (grid d) c r y - heat P c r x)/(4*d)
  have hh : 0 < h := div_pos (sub_pos.mpr hbad) (by positivity)
  have hu : Rel P d h x y := fun v hv => (hx v hv).trans (le_add_of_nonneg_right (by positivity))
  have ht := refine_limit hd ha hh hc r x y hu
  have he : h*(4*d) = heat (grid d) c r y - heat P c r x := div_mul_cancel₀ _ (by positivity)
  linarith only [ht,he,hbad]
end Wits.Gaussian.V13.Fin.Pack

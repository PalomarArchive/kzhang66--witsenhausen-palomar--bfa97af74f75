/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.AnalysisBase

@[expose] public section
/- Appendix S16. In the jump calculation q_i = g_i/f(c_i). -/
open MeasureTheory Finset
noncomputable section
namespace Wits.Stability
set_option maxHeartbeats 600000

def scoreL (s d : ℝ) := s^2 + 2*d

theorem score_parts (p r a b da db : ℝ) :
    (p-r)*(scoreL b db-scoreL a da) - (p+r)*(a-b)^2 =
    2*((p*a-r*b)*(b-a) + (p-r)*(db-da)) := by
  unfold scoreL
  ring

theorem score_bound {B y a b da db : ℝ}
    (ha : |a| ≤ |y|+B) (hb : |b| ≤ |y|+B)
    (hd : -1 ≤ da) (he : -1 ≤ db)
    (ha' : da ≤ (|y|+B)^2-1) (hb' : db ≤ (|y|+B)^2-1) :
    |scoreL b db-scoreL a da| ≤ (12+8*B^2)*(1+y^2) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg a) ha 2
  have h2 := pow_le_pow_left₀ (abs_nonneg b) hb 2
  rw [sq_abs] at h1 h2
  unfold scoreL
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (|y|-B),sq_abs y,
    mul_nonneg (sq_nonneg B) (sq_nonneg y),sq_nonneg a,sq_nonneg b]

theorem threshold_integral (w f : ℝ) (hf : 0 < f) :
    (∫ t in (0:ℝ)..w/(2*f), w-2*t*f) = w^2/(4*f) := by
  let F := fun t : ℝ => w*t-t^2*f
  have hd (t : ℝ) : HasDerivAt F (w-2*t*f) t := by
    unfold F
    convert ((hasDerivAt_id' t).const_mul w).sub (((hasDerivAt_id' t).pow 2).mul_const f) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t _ => hd t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  unfold F
  field_simp
  ring

theorem fourth_power {e W C c d M D : ℝ}
    (he : 0 ≤ e) (hw : 0 ≤ W) (hc : 0 ≤ c) (hd : 0 ≤ d) (hC : 1 ≤ C)
    (hm : e+C*W ≤ M) (h : 0 ≤ D)
    (hu : D ≤ Real.sqrt e + Real.sqrt (C*W) + Real.sqrt (c*e+d*Real.sqrt (e+C*W))) :
    D^4 ≤ 18*((1+c)^2*M+d^2)*C*(e+W) := by
  let V := e+C*W
  have hc0 : 0 ≤ C := by linarith
  have hv : 0 ≤ V := by unfold V; positivity
  have he' : e ≤ V := by unfold V; nlinarith
  have hv' : V ≤ C*(e+W) := by unfold V; nlinarith
  have h1 : D^2 ≤ 3*((1+c)*V+d*Real.sqrt V) := by
    let a := Real.sqrt e
    let b := Real.sqrt (C*W)
    let z := Real.sqrt (c*e+d*Real.sqrt V)
    have ha : a^2 = e := Real.sq_sqrt he
    have hb : b^2 = C*W := Real.sq_sqrt (by positivity)
    have hz : z^2 = c*e+d*Real.sqrt V := Real.sq_sqrt (by positivity)
    have ht : D^2 ≤ (a+b+z)^2 := pow_le_pow_left₀ h hu 2
    have hcs : (a+b+z)^2 ≤ 3*(a^2+b^2+z^2) := by
      linarith [sq_nonneg (a-b),sq_nonneg (a-z),sq_nonneg (b-z)]
    have hv0 : V = e+C*W := rfl
    linarith [mul_le_mul_of_nonneg_left he' hc]
  have hm0 : 0 ≤ M := hv.trans hm
  have h2 : D^4 ≤ 18*((1+c)^2*M+d^2)*V := by
    have hx := pow_le_pow_left₀ (sq_nonneg D) h1 2
    have hi := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show V ≤ M from hm) hv)
      (sq_nonneg (1+c))
    have hj := congrArg (fun t => d^2*t) (Real.sq_sqrt hv)
    linarith [sq_nonneg ((1+c)*V-d*Real.sqrt V)]
  apply h2.trans
  rw [mul_assoc _ C]
  exact mul_le_mul_of_nonneg_left hv' (by positivity)

theorem swap (K x y a b : ℝ) :
    K*((b-x)^2+(a-y)^2-(a-x)^2-(b-y)^2) = 2*K*(y-x)*(b-a) := by ring

variable {ι : Type}
def coeff (s : Finset ι) (a q : ι → ℝ) := ∑ i ∈ s, (a i)^4/q i
def mass (s : Finset ι) (a t : ι → ℝ) := 2*∑ i ∈ s, (a i)^2*t i
def price (s : Finset ι) (K : ℝ) (q t : ι → ℝ) := 2*K*∑ i ∈ s, q i*(t i)^2

theorem sharp_finite (s : Finset ι) (a q t : ι → ℝ) (K : ℝ)
    (hk : 0 < K) (hq : ∀ i ∈ s, 0 < q i) :
    mass s a t ^ 2 ≤ (2/K)*coeff s a q*price s K q t := by
  let u := fun i => a i^2 / Real.sqrt (q i)
  let v := fun i => Real.sqrt (q i)*t i
  have h := Finset.sum_mul_sq_le_sq_mul_sq s u v
  have h1 : ∑ i ∈ s, u i*v i = ∑ i ∈ s, a i^2*t i := by
    apply sum_congr rfl
    intro i hi
    have hq' := Real.sqrt_pos.mpr (hq i hi)
    unfold u v
    field_simp
  have h2 : ∑ i ∈ s, u i^2 = coeff s a q := by
    apply sum_congr rfl
    intro i hi
    unfold u
    rw [div_pow,Real.sq_sqrt (hq i hi).le]
    ring
  have h3 : ∑ i ∈ s, v i^2 = ∑ i ∈ s, q i*t i^2 := by
    apply sum_congr rfl
    intro i hi
    unfold v
    rw [mul_pow,Real.sq_sqrt (hq i hi).le]
  rw [h1,h2,h3] at h
  unfold mass price
  rw [show ∀ x y : ℝ, 2/K*x*(2*K*y) = 4*x*y by intro; intro; field_simp; ring]
  linarith

theorem optimal_allocation (s : Finset ι) (a q : ι → ℝ) (K c : ℝ)
    (hq : ∀ i ∈ s, 0 < q i) :
    let t := fun i => c*a i^2/q i
    price s K q t = 2*K*c^2*coeff s a q ∧ mass s a t = 2*c*coeff s a q := by
  dsimp
  unfold price coeff mass
  constructor
  · rw [mul_assoc (2*K)]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hp := hq i hi
    field_simp
  · rw [mul_assoc (2:ℝ) c]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

theorem equality_sharp (s : Finset ι) (a q : ι → ℝ) (K c : ℝ) (hk : 0 < K)
    (hq : ∀ i ∈ s, 0 < q i) :
    let t := fun i => c*a i^2/q i
    mass s a t ^ 2 = (2/K)*coeff s a q*price s K q t := by
  obtain ⟨h1,h2⟩ := optimal_allocation s a q K c hq
  dsimp
  rw [h1,h2]
  field_simp
end Wits.Stability

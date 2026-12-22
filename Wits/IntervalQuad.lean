/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.KernelApprox

@[expose] public section
/- Finite interval integral of the unnormalised standard Gaussian,
   with a rational, a priori error certificate. -/
open Set MeasureTheory
namespace Wits.Gaussian.Quad
set_option maxHeartbeats 1400000
def step (a b : ℚ) (n : ℕ) := (b-a)/n
def point (a b : ℚ) (n i : ℕ) := a+i*step a b n
def area (a b : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, step a b n * kernel n (point a b n i)
def factor (a b : ℚ) := (b-a)*((|a|+|b|)^4 + (b-a)*(|a|+|b|))

theorem shape_cont : Continuous shape := by unfold shape;fun_prop

theorem interval_error {a b t E : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, |t-shape x| ≤ E) :
    |(b-a)*t - ∫ x in a..b, shape x| ≤ (b-a)*E := by
  have h1 : (∫ _ in a..b, t-E) ≤ (∫ x in a..b, shape x) := by
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (shape_cont.intervalIntegrable _ _) ?_
    intro x hx
    linarith [(abs_le.mp (h x hx)).2]
  have h2 : (∫ x in a..b, shape x) ≤ (∫ _ in a..b, t+E) := by
    refine intervalIntegral.integral_mono_on hab (shape_cont.intervalIntegrable _ _)
      intervalIntegrable_const ?_
    intro x hx
    linarith [(abs_le.mp (h x hx)).1]
  rw [intervalIntegral.integral_const,smul_eq_mul] at h1 h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem piece {a b : ℚ} {n : ℕ} {R : ℝ} (hn : 0 < n) (hab : a ≤ b)
    (ha : |(a:ℝ)| ≤ R) (hb : |(b:ℝ)| ≤ R) :
    |((b:ℝ)-a)*(kernel n a:ℝ) - ∫ x in (a:ℝ)..(b:ℝ), shape x| ≤
      ((b:ℝ)-a)*(R^4/n+((b:ℝ)-a)*R) := by
  apply interval_error (by exact_mod_cast hab)
  intro x hx
  have hh : |x| ≤ R := abs_le.mpr ⟨(abs_le.mp ha).1.trans hx.1,hx.2.trans (abs_le.mp hb).2⟩
  have hu : (a:ℝ)^4 ≤ R^4 := by
    simpa only [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 4
  have hv : |(a:ℝ)-x| ≤ (b:ℝ)-a := by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.1)];linarith [hx.2]
  exact (abs_sub_le _ (shape a) _).trans (add_le_add
    ((approximation hn a).trans (div_le_div_of_nonneg_right hu (Nat.cast_nonneg n)))
    ((shape_lip ha hh).trans (mul_le_mul_of_nonneg_right hv ((abs_nonneg _).trans ha))))

theorem points {a b : ℚ} {n : ℕ} (hn : 0 < n) (hab : a ≤ b) :
    point a b n 0 = a ∧ point a b n n = b ∧ Monotone (point a b n) ∧
      ∀ i, point a b n (i+1)-point a b n i = step a b n := by
  refine ⟨by simp [point],?_,?_,?_⟩
  · rw [point,step,mul_div_cancel₀ _ (by positivity)]
    ring
  · intro i j hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij)
      (div_nonneg (sub_nonneg.mpr hab) (by positivity)))
  intro i
  unfold point
  push_cast
  ring

theorem area_error {a b : ℚ} {n : ℕ} (hn : 0 < n) (hab : a ≤ b) :
    |(area a b n:ℝ) - ∫ x in (a:ℝ)..(b:ℝ), shape x| ≤ (factor a b:ℝ)/n := by
  let f (i) := (point a b n i:ℝ)
  let R := |(a:ℝ)|+|(b:ℝ)|
  obtain ⟨h0,h1,hm,hs⟩ := points hn hab
  have hf (i) (hi : i ≤ n) : |f i| ≤ R := by
    have h : a ≤ point a b n i := h0.symm.le.trans (hm (Nat.zero_le i))
    have h' : point a b n i ≤ b := (hm hi).trans h1.le
    have ha : (a:ℝ) ≤ f i := by unfold f;exact_mod_cast h
    have hb : f i ≤ (b:ℝ) := by unfold f;exact_mod_cast h'
    unfold R
    exact abs_le.mpr ⟨by linarith [neg_le_abs (a:ℝ),abs_nonneg (b:ℝ)],
      by linarith [le_abs_self (b:ℝ),abs_nonneg (a:ℝ)]⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := f) (n := n) (fun _ _ => shape_cont.intervalIntegrable _ _)
  rw [show f 0 = a by simp [f,h0],show f n = b by simp [f,h1]] at hsum
  rw [area,Rat.cast_sum,← hsum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let L := (step a b n:ℝ)*(R^4/n+(step a b n:ℝ)*R)
  have hh (i : ℕ) (hi : i ∈ Finset.range n) :
      |((step a b n * kernel n (point a b n i):ℚ):ℝ) - ∫ x in f i..f (i+1), shape x| ≤ L := by
    have hu := Finset.mem_range.mp hi
    have he := piece hn (hm (Nat.le_succ i)) (hf i hu.le) (hf _ hu)
    rw [← Rat.cast_sub,hs] at he
    rw [Rat.cast_mul]
    exact he
  apply (Finset.sum_le_sum hh).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold L R step factor
  push_cast
  have h : (0:ℝ) < n := by positivity
  exact le_of_eq (by field_simp)
end Wits.Gaussian.Quad

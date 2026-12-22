/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.AnalysisBase
public import Mathlib.Analysis.Real.Pi.Bounds
public import Wits.Geometry

@[expose] public section
/- Appendix D. The measure ρ is the source restricted to a cell. -/
open MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Wits.Cells
set_option maxHeartbeats 550000
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {K m : ℝ} {R : ℝ → ℝ}

theorem row_integral (K : ℝ) (R : ℝ → ℝ) (v : ℝ)
    (h1 : Integrable (fun x => x) ρ) (h2 : Integrable (fun x => x^2) ρ)
    (hc : (∫ x, x ∂ρ) = ρ.real univ*m) :
    (∫ x, row K R x v ∂ρ) = K*(∫ x, x^2 ∂ρ) - K*ρ.real univ*m^2 +
      ρ.real univ * row K R m v := by
  have h : ∀ x, row K R x v = K*x^2-2*K*v*x + (K*v^2+R v) := by
    intro x; unfold row; ring
  have hi : Integrable (fun x => K*x^2-2*K*v*x) ρ :=
    (h2.const_mul K).sub (h1.const_mul (2*K*v))
  simp_rw [h]
  rw [integral_add hi (integrable_const _),integral_sub (h2.const_mul K) (h1.const_mul (2*K*v)),
    integral_const_mul K,integral_const_mul (2*K*v),integral_const,smul_eq_mul,hc]
  ring

theorem pooled (v : ℝ) (Φ : ℝ → ℝ)
    (h1 : Integrable (fun x => x) ρ) (h2 : Integrable (fun x => x^2) ρ)
    (hΦ : Integrable Φ ρ) (hc : (∫ x, x ∂ρ) = ρ.real univ*m)
    (hm : Opt K R m v) (hval : row K R m v = K*m^2-2*K*Φ m) :
    (∀ w, (∫ x, row K R x v ∂ρ) ≤ ∫ x, row K R x w ∂ρ) ∧
    (∫ x, row K R x v ∂ρ) - (∫ x, K*x^2-2*K*Φ x ∂ρ) =
        2*K*((∫ x, Φ x ∂ρ)-ρ.real univ*Φ m) := by
  constructor
  · intro w
    rw [row_integral K R v h1 h2 hc,row_integral K R w h1 h2 hc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm w) ENNReal.toReal_nonneg)
  · rw [row_integral K R v h1 h2 hc,hval,integral_sub (h2.const_mul K) (hΦ.const_mul (2*K)),
      integral_const_mul K,integral_const_mul (2*K)]
    ring

theorem interval_moment (a b m : ℝ) (hab : a ≤ b) :
    (b-a)^3/12 ≤ ∫ x in a..b, (x-m)^2 := by
  have hd (x : ℝ) : HasDerivAt (fun z => (z-m)^3/3) ((x-m)^2) x := by
    convert (((hasDerivAt_id' x).sub_const m).pow 3).div_const 3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => (z-m)^3/3) (fun x _ => hd x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  linarith [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (a+b-2*m))]

theorem cubic {ι : Type} (s : Finset ι) (w : ι → ℝ) (hn : s.Nonempty)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i)^3 ≤ (s.card:ℝ)^2 * ∑ i ∈ s, (w i)^3 := by
  let u := ∑ i ∈ s, w i
  let n : ℝ := s.card
  have hn' : 0 < n := by unfold n; exact_mod_cast Finset.card_pos.mpr hn
  have hu : 0 ≤ u := Finset.sum_nonneg hw
  have h : ∀ i ∈ s, 3*u^2*n*w i - 2*u^3 ≤ n^3*(w i)^3 := by
    intro i hi
    have hx : 0 ≤ n*w i+2*u := add_nonneg (mul_nonneg hn'.le (hw i hi)) (by positivity)
    linarith [mul_nonneg (sq_nonneg (n*w i-u)) hx]
  have h' := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at h'
  change 3*u^2*n*u-n*(2*u^3) ≤ n^3*_ at h'
  change u^3 ≤ n^2*_
  apply le_of_mul_le_mul_left _ hn'
  linarith

theorem finite_lower {ι : Type} (s : Finset ι) (w : ι → ℝ) (hn : s.Nonempty)
    (hw : ∀ i ∈ s, 0 ≤ w i) (σ D φ J : ℝ) (hs : 0 < σ) (hk : 0 < K) (hd : 0 < D)
    (hφ : 0 < φ) (hp : ∑ i ∈ s, w i = 2*σ)
    (hj : K*(φ/σ)/(12*D)*(∑ i ∈ s, (w i)^3) ≤ J) :
    (2*φ/(3*D))*(K*σ^2/(s.card:ℝ)^2) ≤ J := by
  have hc := cubic s w hn hw
  rw [hp] at hc
  have hn' : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hn
  calc
    _ = K*(φ/σ)/(12*D)*((2*σ)^3/(s.card:ℝ)^2) := by field_simp; ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by positivity : (0:ℝ)<(s.card:ℝ)^2)).mpr (by rwa [mul_comm _ ((s.card:ℝ)^2)]))
      (by positivity : 0 ≤ K*(φ/σ)/(12*D))) hj

theorem numerical_upper : 12*Real.sqrt (2*Real.pi)*(1+Real.sqrt (3*Real.pi/2)) < 96 := by
  have h1 : Real.sqrt (2*Real.pi) < 2.51 := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi),Real.pi_lt_d4]
  have h2 : Real.sqrt (3*Real.pi/2) < 2.18 := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 3*Real.pi/2),Real.pi_lt_d4]
  nlinarith [mul_lt_mul_of_pos_left h2 (Real.sqrt_pos.mpr (by positivity : 0 < 2*Real.pi))]

theorem quantile_ratio {z r : ℝ} (hr : z ≤ r) (hm : 1/2 ≤ r) : (1+z)/3 ≤ r := by linarith

theorem quantile_lower {σ r N D J : ℝ} (hs : 0 < σ) (hr : 0 < r) (hn : 0 < N)
    (hd : 0 < D)
    (hj : K*(σ/r)^3*(Real.exp (-3/2)*r/(3*N*σ))/(12*D) ≤ J) :
    Real.exp (-3/2)*K*σ^2/(36*N*r^2*D) ≤ J := by
  convert hj using 1
  field_simp
  ring

theorem quantile_density {z u : ℝ} (hz : 0 ≤ z) (hl : 0 ≤ u) (hu : u ≤ 1/(1+z)) :
    Real.exp (-3/2) * Real.exp (-z^2/2) ≤ Real.exp (-(z+u)^2/2) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  have h := (le_div_iff₀ (by positivity : 0 < 1+z)).mp hu
  have h1 : u ≤ 1 := by nlinarith
  nlinarith

theorem allocation {ι : Type} (s : Finset ι) (w : ι → ℝ) (N : ℕ)
    (h : s.card+1 ≤ N) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : 0 < ∑ i ∈ s, w i) :
    let n := fun i => 1 + ⌊(↑(N-s.card-1):ℝ)*w i / ∑ j ∈ s, w j⌋₊
    1 + ∑ i ∈ s, n i ≤ N := by
  let t := ∑ i ∈ s, w i
  let M := N-s.card-1
  let p := fun i => (M:ℝ)*w i/t
  have h₁ : ∑ i ∈ s, (⌊p i⌋₊ : ℝ) ≤ ∑ i ∈ s, p i := by
    apply Finset.sum_le_sum
    intro i hi
    exact Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw i hi)) hs.le)
  have he : ∑ i ∈ s, p i = M := by
    unfold p
    rw [← Finset.sum_div,← Finset.mul_sum]
    change (M:ℝ)*t/t = _
    exact mul_div_cancel_right₀ _ hs.ne'
  rw [he] at h₁
  have h₂ : ∑ i ∈ s, ⌊p i⌋₊ ≤ M := by exact_mod_cast h₁
  change 1 + ∑ i ∈ s, (1+⌊p i⌋₊) ≤ N
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Nat.cast_id]
  unfold M at h₂
  omega
end Wits.Cells

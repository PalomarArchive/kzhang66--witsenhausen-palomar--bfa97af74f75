/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionMills

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open TableBound
variable {p : Parameters} {S h : ℝ → ℝ} {a b C w v z : ℝ} {N : ℕ}

theorem constant_floor (ha : Admissible p.source S h) (hab : a ≤ b)
    (hC : control p a b C) (hw : 0 ≤ w) (hf : ∀ x ∈ Icc a b, w ≤ dens p x)
    (hv : ∀ x ∈ Ioc a b, S x = v) :
    p.k^2*(b-a)^3*w/(12*D p C) ≤ p.cost S h-p.optimum := by
  obtain ⟨L,m,hi,hn,he,hh⟩ := squared_loss ha hab hC hw hf
  have h1 := Cells.interval_moment a b (m v) hab
  rw [intervalIntegral.integral_of_le hab] at h1
  have hd := D_pos p C
  apply le_trans _ ((setIntegral_le_integral (s := Ioc a b) hi (.of_forall hn)).trans he)
  refine le_trans (b := ∫ x in Ioc a b, w*(p.k^2/D p C)*(x-m v)^2) ?_ ?_
  · rw [integral_const_mul]
    convert mul_le_mul_of_nonneg_left h1 (show 0 ≤ w*(p.k^2/D p C) by positivity) using 1
    ring
  apply setIntegral_mono_on ((show Continuous (fun x => w*(p.k^2/D p C)*(x-m v)^2)
    by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self) hi.integrableOn measurableSet_Ioc
  intro x hx
  simpa only [hv x hx] using hh x (Ioc_subset_Icc_self hx)

theorem outer_control (p : Parameters) (hz : 0 ≤ z) :
    control p (p.σ*z) (p.σ*z+p.σ/(1+z)) (14*p.σ*(1+z)) := by
  intro x hx v hv
  have hs := p.hs
  have h1 : p.σ/(1+z) ≤ p.σ := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have h2 : 0 ≤ x := (mul_nonneg hs.le hz).trans hx.1
  have h3 : x^2 ≤ (p.σ*(1+z))^2 :=
    pow_le_pow_left₀ h2 (by linarith [hx.2]) _
  have h4 : |v-x| ≤ 3*p.σ*(1+z) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    have hh := pow_le_pow_left₀ hs.le (show p.σ ≤ p.σ*(1+z) by nlinarith) 2
    nlinarith only [hv,h3,hh,sq_nonneg p.σ]
  have h5 := abs_add_le (v-x) x
  rw [sub_add_cancel,abs_of_nonneg h2] at h5
  nlinarith [hx.2]

theorem outer_density (p : Parameters) (hz : 0 ≤ z) (_hN : 0 < N)
    (hQ : TableBound.Q z = 1/(N:ℝ)) {x : ℝ}
    (hx : x ∈ Icc (p.σ*z) (p.σ*z+p.σ/(1+z))) :
    Real.exp (-3/2)*(1+z)/(3*N*p.σ) ≤ dens p x := by
  have hs := p.hs
  have h1 := mills hz
  rw [hQ] at h1
  have h2 : |x| ≤ p.σ*(z+1/(1+z)) := by
    rw [abs_of_nonneg ((mul_nonneg hs.le hz).trans hx.1),mul_add,mul_one_div]
    exact hx.2
  apply le_trans _ (density_min p h2)
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ hs.le
  calc
    _ = Real.exp (-3/2)*((1+z)*(1/(N:ℝ))/3) := by ring
    _ ≤ Real.exp (-3/2)*bell z := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ ≤ _ := by
      rw [bell_eq,bell_eq,mul_left_comm]
      unfold Quad.shape
      simp only [← neg_div]
      exact mul_le_mul_of_nonneg_left (Cells.quantile_density hz (by positivity) le_rfl) norm_pos.le

theorem outer_floor (ha : Admissible p.source S h) (hz : 0 ≤ z) (hN : 0 < N)
    (hQ : TableBound.Q z = 1/(N:ℝ)) (hv : ∀ x > p.σ*z, S x = v) :
    Real.exp (-3/2)*p.k^2*p.σ^2/(36*N*(1+z)^2*(1+(13+196*p.σ^2*(1+z)^2)/p.k^2)) ≤
      p.cost S h-p.optimum := by
  have hs := p.hs
  have he := constant_floor ha (le_add_of_nonneg_right (by positivity : 0 ≤ p.σ/(1+z)))
    (outer_control p hz) (by positivity : 0 ≤ Real.exp (-3/2)*(1+z)/(3*N*p.σ))
    (fun _ hx => outer_density p hz hN hQ hx) (fun x hx => hv x hx.1)
  rw [add_sub_cancel_left] at he
  rw [show 1+(13+196*p.σ^2*(1+z)^2)/p.k^2 = D p (14*p.σ*(1+z)) by unfold D;ring]
  exact Cells.quantile_lower hs (by positivity) (by positivity) (D_pos _ _) he

end Wits.Gaussian.Resolution

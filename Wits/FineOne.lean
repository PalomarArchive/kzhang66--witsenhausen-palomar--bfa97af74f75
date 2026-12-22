/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineCode
public import Wits.FineSupport

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {C d f W e : ℝ} {I J : Set ℝ} {M : ℕ}

theorem moment_exact (hab : a ≤ b) :
    (∫ x in Ioc a b, (x-(a+b)/2)^2) = (b-a)^3/12 := by
  let m := (a+b)/2
  have hd (x : ℝ) : HasDerivAt (fun z => (z-m)^3/3) ((x-m)^2) x := by
    convert (((hasDerivAt_id' x).sub_const m).pow 3).div_const 3 using 1
    ring
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => (z-m)^3/3) (fun x _ => hd x)
      (by apply Continuous.intervalIntegrable;fun_prop)]
  unfold m
  ring

theorem one_regular (ht : T ∈ p.canonical) (hab : a ≤ b) (hc : Icc a b ⊆ clear T)
    (hd : ∀ z ∈ Icc a b, deriv T z ≤ d) (hf : ∀ z ∈ Icc a b, dens p z ≤ f) :
    Code p T (Ioc a b) 1 (p.k^2/12*(b-a)^2*(f*d*b-f*d*a)) := by
  let m := (a+b)/2
  have hm : m ∈ Icc a b := ⟨by unfold m;linarith,by unfold m;linarith⟩
  have hp := (hc hm).2.le.trans (hd _ hm)
  apply Code.single (T m)
  have hi : IntegrableOn (fun x => p.k^2*f*d*(x-m)^2) (Ioc a b) :=
    (show Continuous (fun x => p.k^2*f*d*(x-m)^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine le_trans (b := ∫ x in Ioc a b, p.k^2*f*d*(x-m)^2) ?_ ?_
  · apply setIntegral_mono_on (charge_integrable ht (S := fun _ => T m)
      measurable_const finite_range_const).integrableOn hi measurableSet_Ioc
    intro x hx
    have hx' := Ioc_subset_Icc_self hx
    change dens p x * err p T m x ≤ _
    apply (mul_le_mul_of_nonneg_left (err_regular ht hc hd hm hx') (d_pos p x).le).trans
    apply (mul_le_mul_of_nonneg_right (hf _ hx') (by positivity : 0 ≤ p.k^2*d*(x-m)^2)).trans
    exact le_of_eq (by ring)
  unfold m
  rw [integral_const_mul,moment_exact hab]
  exact le_of_eq (by ring)

def rough (p : Parameters) (T : ℝ → ℝ) (x : ℝ) := 24*p.maxDensity*T x
theorem rough_increasing (ht : T ∈ p.canonical) : Monotone (rough p T) :=
  fun _ _ h => mul_le_mul_of_nonneg_left ((Gain.target ht).inc.monotone h)
    (by have := p.maxDensity_nn;positivity)
theorem one_rough (ht : T ∈ p.canonical) (hab : a ≤ b) :
    Code p T (Ioc a b) 1 (p.k^2/12*(b-a)^2*(rough p T b-rough p T a)) := by
  let C := p.maxDensity*(2*p.k^2*(T b-T a)*(b-a))
  apply Code.single (T a)
  refine le_trans (b := ∫ _x in Ioc a b, C) ?_ ?_
  · apply setIntegral_mono_on (charge_integrable ht (S := fun _ => T a)
      measurable_const finite_range_const).integrableOn
      ((integrableOn_const (ne_of_lt (by simp)))) measurableSet_Ioc
    intro x hx
    have hu := (Gain.target ht).inc.monotone
    have h1 := err_pair ht a a x
    rw [show err p T a a = 0 by unfold err Remote.score;ring,zero_add] at h1
    change dens p x * err p T a x ≤ _
    have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right (hu hx.2) (T a))
      (by positivity : 0 ≤ 2*p.k^2)
    have ht' := sub_nonneg.mpr (hu hab)
    have h3 := h1.trans ((mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hx.1.le)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) (by positivity)))
    have h4 := sub_nonneg.mpr hab
    exact (mul_le_mul_of_nonneg_left h3 (d_pos p x).le).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Gain.density_cap p x)) (by positivity))
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hab,smul_eq_mul]
  unfold C rough
  exact le_of_eq (by ring)

end Wits.Gaussian.Fine

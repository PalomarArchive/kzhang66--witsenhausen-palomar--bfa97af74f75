/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FullSequence

@[expose] public section
/- The generating function of every optimal description, L479-484.
   Compare two analytic functions after multiplying out the denominators. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Gaussian
open Search
set_option maxHeartbeats 1150000

theorem clip_interior {x y a : ℝ} (h : Uniform.clip a x = y) (hi : |y| < a) :
    x = y := by
  rw [Uniform.clip] at h
  obtain ⟨hl,hu⟩ := abs_lt.mp hi
  rcases le_total (min a x) (-a) with ht|ht
  · rw [max_eq_left ht] at h
    linarith
  rw [max_eq_right ht] at h
  rcases le_total a x with hr|hr
  · rw [min_eq_left hr] at h
    linarith
  rwa [min_eq_right hr] at h

theorem P_zero (σ : ℝ) (a : Profile) : P σ a 0 = 1 := by
  rw [P_sum,tsum_eq_single 0]
  · simp [terms]
  intro j hj
  rw [zero_pow hj,mul_zero]

theorem log_deriv_identity {A B : ℝ → ℝ} (ha : ∀ x, AnalyticAt ℝ A x)
    (hb : ∀ x, AnalyticAt ℝ B x) (hp : ∀ x, 0 < B x) (h₀ : A 0 = 1) (h₁ : B 0 = 1)
    (he : ∀ᶠ x in 𝓝 0, 0 < A x ∧ deriv A x / A x = deriv B x / B x) : A = B := by
  let D := fun x => deriv A x * B x - A x * deriv B x
  have hd : AnalyticOnNhd ℝ D univ :=
    fun x _ => ((ha x).deriv.fun_mul (hb x)).fun_sub ((ha x).fun_mul (hb x).deriv)
  have hz : D =ᶠ[𝓝 0] 0 := by
    filter_upwards [he] with x hx
    have h := (div_eq_div_iff hx.1.ne' (hp x).ne').mp hx.2
    change deriv A x * B x - A x * deriv B x = 0
    rw [h,mul_comm (deriv B x),sub_self]
  have hg := hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ _) hz
  have hc : Differentiable ℝ (fun x => A x / B x) :=
    fun x => (ha x).differentiableAt.div (hb x).differentiableAt (hp x).ne'
  have hv (x : ℝ) : deriv (fun y => A y/B y) x = 0 := by
    change deriv (A / B) x = 0
    rw [deriv_div (ha x).differentiableAt (hb x).differentiableAt (hp x).ne']
    change D x / B x ^ 2 = 0
    rw [show D x = 0 from hg (mem_univ x),zero_div]
  funext x
  have he' := is_const_of_deriv_eq_zero hc hv x 0
  rw [h₀,h₁,div_one,div_eq_iff (hp x).ne',one_mul] at he'
  exact he'

theorem recover_generating {μ : Measure ℝ} [IsProbabilityMeasure μ] {σ : ℝ} {a : Profile}
    (hi : Integrable (fun u => u^2) μ) (hn : Real.sqrt (∫ u, u^2 ∂μ) ≤ 2*σ)
    (he : trial σ a = post μ) : P σ a = fun y => density μ y / density μ 0 := by
  obtain ⟨b,hb⟩ := represent_P hi hn
  rw [← hb]
  refine log_deriv_identity (P_analytic σ a) (P_analytic σ b)
    (by intro y;rw [hb];exact div_pos (density_pos _ _) (density_pos _ _)) (P_zero _ _) (P_zero _ _) ?_
  let L := fun y : ℝ => (1/4)*Real.exp (-y^2-4*(σ+1)^2)
  have hz : L 0 < P σ a 0 := by
    rw [P_zero,← P_zero σ b,hb]
    exact normalized_floor hi hn 0
  have hc : Continuous L := by unfold L;fun_prop
  filter_upwards [hc.continuousAt.eventually_lt (P_analytic σ a 0).continuousAt hz] with y hy
  refine ⟨lt_trans (by unfold L; positivity) hy,?_⟩
  have hh := congrFun he y
  rw [trial,max_eq_left hy.le] at hh
  have hm : |post μ y-y| < |y|+2*(σ+1) := by
    obtain ⟨h₁,h₂,h₃⟩ := posterior_bound hi y
    exact (le_of_sq_le_sq (h₁.trans (h₂.trans h₃))
      (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).trans_lt (by linarith)
  have hu := clip_interior (eq_sub_iff_add_eq'.mpr hh) hm
  have hd : DifferentiableAt ℝ (density μ) y := by
    rw [show density μ = fun z => unitFactor * Z μ z from funext (density_eq μ)]
    exact ((Zderiv μ y).const_mul _).differentiableAt
  rw [hu,hb,deriv_div_const,div_div_div_cancel_right₀ (density_pos μ 0).ne']
  linarith [score_normalized μ y]

namespace Parameters
theorem optimal_density (p : Parameters) {r : Bits} (hf : p.F r = p.optimum) :
    P p.σ (profile r) = fun y => p.obs (p.T r) y / p.obs (p.T r) 0 := by
  obtain ⟨ha,hl,hu⟩ := p.decoded r
  have hc := le_antisymm (hl.trans hf.le) hu
  letI : IsProbabilityMeasure (p.source.map (p.T r)) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  exact recover_generating (signal_moment p.source_moment.1 ha).2.1
    (p.signal_norm ha (hc.le.trans ((cost_lower p.Kpos p.zero_policy.1).trans_eq p.zero_policy.2)))
    (p.optimal_receiver hc)
end Parameters
end Wits.Gaussian

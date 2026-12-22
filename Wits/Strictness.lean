/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Smoothing

@[expose] public section
/- Sections 2, 5 and 6. A signal with any atom in its law cannot be optimal,
   regardless of whether the infimum over all policies is attained. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian
open Search
set_option maxHeartbeats 800000

theorem strict_posterior {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable (fun u => u^2) μ) {K : ℝ} (hk : 0 < K) {T : ℝ → ℝ}
    (ht : ∀ x, Opt K (R (post μ)) x (T x)) : StrictMono T :=
  strict_choice hk (risk_smooth (post_cont _) (Real.sqrt_nonneg _) (post_growth hi)) ht

theorem chosen_unbounded {K : ℝ} {h T : ℝ → ℝ} (hk : 0 < K)
    (ht : ∀ x, Opt K (R h) x (T x)) : Tendsto T atTop atTop ∧ Tendsto T atBot atBot := by
  constructor
  · apply tendsto_atTop.2
    intro b
    let a := (K*(b+1)^2+R h (b+1))/(2*K) + 1
    filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (0:ℝ)] with x hx hx'
    by_contra! hlt
    have h1 := ht x (b+1)
    unfold row at h1
    have h2 : K*(b+1)^2+R h (b+1) < x*(2*K) := by
      rw [← div_lt_iff₀ (by positivity)]
      unfold a at hx
      linarith
    linarith [R_nn h (T x),mul_nonneg hk.le (sq_nonneg (T x)),
      mul_le_mul_of_nonneg_left hlt.le (show 0 ≤ x*(2*K) by positivity)]
  · apply tendsto_atBot.2
    intro b
    let a := -(K*(b-1)^2+R h (b-1))/(2*K) - 1
    filter_upwards [eventually_le_atBot a, eventually_le_atBot (0:ℝ)] with x hx hx'
    by_contra! hlt
    have h1 := ht x (b-1)
    unfold row at h1
    have h2 : x*(2*K) < -(K*(b-1)^2+R h (b-1)) := by
      rw [← lt_div_iff₀ (by positivity)]
      unfold a at hx
      linarith
    linarith [R_nn h (T x),mul_nonneg hk.le (sq_nonneg (T x)),
      mul_le_mul_of_nonneg_left hlt.le (show 0 ≤ (-x)*(2*K) by have := neg_nonneg.mpr hx'; positivity)]

namespace Parameters
variable (p : Parameters)
theorem strict_decoded (r : Bits) : StrictMono (p.T r) :=
  strict_choice p.Kpos
    (risk_smooth (trial_cont _ _) (by have := p.hs; positivity) (trial_bound p.hs (profile r)))
    (fun x => (p.signal_last r x).1)

theorem optimum_diffuse {S h : ℝ → ℝ} (ha : Admissible p.source S h)
    (ho : p.cost S h = p.optimum) {C : Set ℝ} (hc : C.Countable) :
    p.source (S ⁻¹' C) = 0 := by
  obtain ⟨r,_,he⟩ := p.exact_optimal_rep ha ho
  refine (measure_congr ?_).trans ((hc.preimage (p.strict_decoded r).injective).measure_zero p.source)
  filter_upwards [he.1] with x hx
  change S x ∈ C ↔ p.T r x ∈ C
  rw [hx]

theorem countable_strict {S h : ℝ → ℝ} (ha : Admissible p.source S h)
    (hc : (range S).Countable) : p.optimum < p.cost S h := by
  refine lt_of_le_of_ne (cost_lower p.Kpos ha) (fun h => ?_)
  have he := p.optimum_diffuse ha h.symm hc
  simp at he

theorem constant_tail_strict {S h : ℝ → ℝ} (ha : Admissible p.source S h)
    {a b : ℝ} (ht : ∀ x, b < x → S x = a) : 0 < p.cost S h - p.optimum := by
  apply sub_pos.mpr
  refine lt_of_le_of_ne (cost_lower p.Kpos ha) (fun h => ?_)
  have he := p.optimum_diffuse ha h.symm (countable_singleton a)
  have h0 : p.source (Ioi b) = 0 :=
    measure_mono_null (fun x hx => show S x = a from ht x hx) he
  have hv := gaussianReal_absolutelyContinuous' 0 p.Vpos h0
  simp at hv

theorem bounded_feasible {S : ℝ → ℝ} (hs : Measurable S)
    {B : ℝ} (hb : ∀ x, |S x| ≤ B) :
    Admissible p.source S (post (p.source.map S)) := by
  have h2 (x : ℝ) : (S x)^2 ≤ B^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  refine fitted_admissible p.source_moment.1 (h := fun _ => 0)
    ⟨hs, measurable_const, ?_, ?_⟩
  · apply ((p.source_moment.1.const_mul (2:ℝ)).add (integrable_const (2*B^2))).mono'
      ((hs.sub measurable_id).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    change ‖(S x-x)^2‖ ≤ 2*x^2+2*B^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (S x+x),h2 x]
  · apply (integrable_const (B^2)).mono' (by apply Measurable.aestronglyMeasurable; unfold squareErr; fun_prop)
    filter_upwards with w
    simpa only [squareErr,sub_zero,Real.norm_eq_abs,abs_pow,sq_abs] using h2 w.1

end Parameters
end Wits.Gaussian

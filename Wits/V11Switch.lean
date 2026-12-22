/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Branch

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

theorem continued_inverse (k : 0 < K) (q : ∀ v, AnalyticAt ℝ Q v)
    (i : Convex ℝ I) (hc : c ∈ I) (l : AnalyticOnNhd ℝ L I)
    (e : ∃ᶠ x in 𝓝[≠] c, Opt K Q x (L x)) :
    EqOn (inverseState K Q ∘ L) id I := by
  have a : AnalyticOnNhd ℝ (inverseState K Q ∘ L) I :=
    fun x hx => (analytic_state K q (L x)).comp (l x hx)
  exact a.eqOn_of_preconnected_of_frequently_eq (fun _ _ => analyticAt_id)
    i.isPreconnected hc (e.mono fun _ he => inverse_state k q he)

theorem misses_critical (a : ∀ v, AnalyticAt ℝ F v) (o : IsOpen I)
    (l : AnalyticOnNhd ℝ L I) (e : EqOn (F ∘ L) id I) (hx : x ∈ I) :
    deriv F (L x) ≠ 0 := by
  have h1 := (a (L x)).differentiableAt.hasDerivAt.comp x (l x hx).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (F ∘ L) 1 x :=
    (hasDerivAt_id x).congr_of_eventuallyEq (e.eventuallyEq_of_mem (o.mem_nhds hx))
  intro he
  simpa [he] using h1.unique h2

theorem separate_continuations (a : ∀ v, AnalyticAt ℝ F v)
    (i : Convex ℝ I) (o : IsOpen I) (hc : c ∈ I)
    (l : AnalyticOnNhd ℝ L I) (u : AnalyticOnNhd ℝ U I)
    (el : EqOn (F ∘ L) id I) (eu : EqOn (F ∘ U) id I) (lt : L c < U c) :
    ∃ z, deriv F z = 0 ∧ ∀ x ∈ I, L x < z ∧ z < U x := by
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun t => (a t).continuousAt
  obtain ⟨z,hz,hd⟩ := exists_deriv_eq_zero lt cf.continuousOn
    (show F (L c) = F (U c) from (el hc).trans (eu hc).symm)
  refine ⟨z,hd,fun x hx => ⟨?_,?_⟩⟩
  · by_contra! hm
    obtain ⟨y,hy,he⟩ := i.isPreconnected.intermediate_value hc hx l.continuousOn
      (show z ∈ Icc (L c) (L x) from ⟨hz.1.le,hm⟩)
    exact misses_critical a o l el hy (by rw [he,hd])
  · by_contra! hm
    obtain ⟨y,hy,he⟩ := i.isPreconnected.intermediate_value hx hc u.continuousOn
      (show z ∈ Icc (U x) (U c) from ⟨hm,hz.2.le⟩)
    exact misses_critical a o u eu hy (by rw [he,hd])

theorem branch_cost_derivative (k : 0 < K) (q : ∀ v, AnalyticAt ℝ Q v)
    (l : AnalyticAt ℝ L x) (e : inverseState K Q (L x) = x) :
    HasDerivAt (fun y => row K Q y (L y)) (-2*K*(L x-x)) x := by
  have h := l.differentiableAt.hasDerivAt
  have hq := (q (L x)).differentiableAt.hasDerivAt.comp x h
  unfold inverseState at e
  field_simp at e
  unfold row
  convert! (((h.sub (hasDerivAt_id' x)).pow 2).const_mul K).add hq using 1
  simp only [Pi.sub_apply]
  linear_combination (deriv L x) * (-e)

end Wits.Gaussian.V11

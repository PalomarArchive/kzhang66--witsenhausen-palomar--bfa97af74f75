/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineDensity

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000

open TableBound

/- v8, Theorem 5.1. The asymptotic selection statement is for arbitrary
   subsequences of resolutions tending to infinity. The density assertion
   counts distinct signals actually used, including on intervals containing
   switches. No minimizer at fixed alphabet size is assumed. -/
theorem theorem_5_1 (p : Parameters) :
    (∀ N : ℕ, 1 ≤ N →
      2*bell 1/(3*(1+(13+144*p.σ^2)/p.k^2))*(p.k^2*p.σ^2/(N:ℝ)^2) ≤
        p.JN N-p.optimum ∧ p.JN N-p.optimum < 96*p.k^2*p.σ^2/(N:ℝ)^2) ∧
    (∀ T ∈ p.canonical, Integrable (mass p T) ∧ 0 < (∫ x, mass p T x)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^2*(p.JN n-p.optimum)) atTop (𝓝 (Astar p)) ∧
    (∃ T ∈ p.canonical, A p T = Astar p) ∧ 0 < Astar p ∧
    (∀ (L : ℕ → ℕ) (U H : ℕ → ℝ → ℝ) (V : ℝ → ℝ),
      (∀ n, Admissible p.source (U n) (H n)) → (∀ n, levels (L n) (U n)) →
      Tendsto L atTop atTop →
      Tendsto (fun n => (L n:ℝ)^2*(p.cost (U n) (H n)-p.JN (L n))) atTop (𝓝 0) →
      MemLp V 2 p.source →
      Tendsto (fun n => ∫ x, (U n x - V x)^2 ∂p.source) atTop (𝓝 0) →
      ∃ T ∈ p.canonical, V =ᵐ[p.source] T ∧ A p T = Astar p) ∧
    (∀ T ∈ p.canonical, ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, 0 < L n) →
      ∃ U : ℕ → ℝ → ℝ, (∀ n, Admissible p.source (U n) (p.fit T) ∧
        levels (L n) (U n) ∧ Monotone (U n)) ∧
        Tendsto (fun n => (L n:ℝ)^2*(p.cost (U n) (p.fit T)-p.optimum)) atTop (𝓝 (A p T)) ∧
        ∀ a b, Tendsto (fun n => ((U n '' Ioc a b).ncard:ℝ)/(L n:ℝ)) atTop
          (𝓝 ((∫ x in Ioc a b, mass p T x)/(∫ x, mass p T x)))) :=
  ⟨fun _ => Resolution.eq_finite p,fun _ ht => ⟨mass_integrable ht,mass_positive ht⟩,
    (eq_a p).1,(eq_a p).2.1,(eq_a p).2.2,fun _ _ _ _ => selection,fun _ ht _ => design ht⟩

end Wits.Gaussian.Fine

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackResult
public import Wits.WideTheorem

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

open Trace Gain

theorem theorem_4_3 :
    (∀ p : Parameters, 16 ≤ Real.log (1/p.k) →
      let D := Real.log (1/p.k)
      let r := p.optimum/(p.k^2*M p (4*√D))
      1-4*(Real.log D/D) ≤ r ∧ r ≤ 1+2*(Real.log D/D)) ∧
    (∀ (P : ℕ → Parameters) (U : ℕ → ℝ → ℝ), broad P → (∀ n, U n ∈ (P n).canonical) →
    Tendsto (fun n => (P n).optimum/((P n).k^2*Real.log (1/(P n).k))) atTop (𝓝 (4/3)) ∧
    Tendsto (fun n => (∫ x, (U n x-x)^2 ∂(P n).source)/Real.log (1/(P n).k)) atTop (𝓝 (4/3)) ∧
    Tendsto (fun n => (∫ x, R ((P n).fit (U n)) (U n x) ∂(P n).source) /
        ((P n).k^2*Real.log (1/(P n).k))) atTop (𝓝 0) ∧
    ∀ M γ : ℝ, 0 < M → 0 < γ → γ < 4 →
      Tendsto (fun n => ((marks (P n) (U n) (root (P n)) M γ).card:ℝ) /
        (M*(P n).σ/(2*root (P n)))) atTop (𝓝 1) ∧
      ∀ η : ℝ, 0 < η →
        Tendsto (fun n => ((unusual (P n) (U n) (root (P n)) M γ η).card:ℝ) /
          ((P n).σ/root (P n))) atTop (𝓝 0)) := by
  exact ⟨eq_4_2,fun _ _ hp hc => Wide.theorem_3_3 hp hc⟩
end Wits.Gaussian.V13.Fin.Pack

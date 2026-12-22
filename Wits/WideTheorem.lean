/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideCount

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}

theorem theorem_3_3 (hp : broad P) (hc : ∀ n, U n ∈ (P n).canonical) :
    Tendsto (fun n => (P n).optimum/((P n).k^2*Real.log (1/(P n).k))) atTop (𝓝 (4/3)) ∧
    Tendsto (fun n => (∫ x, (U n x-x)^2 ∂(P n).source)/Real.log (1/(P n).k)) atTop (𝓝 (4/3)) ∧
    Tendsto (fun n => (∫ x, R ((P n).fit (U n)) (U n x) ∂(P n).source) /
        ((P n).k^2*Real.log (1/(P n).k))) atTop (𝓝 0) ∧
    ∀ M γ : ℝ, 0 < M → 0 < γ → γ < 4 →
      Tendsto (fun n => ((marks (P n) (U n) (root (P n)) M γ).card:ℝ) /
        (M*(P n).σ/(2*root (P n)))) atTop (𝓝 1) ∧
      ∀ η : ℝ, 0 < η →
        Tendsto (fun n => ((unusual (P n) (U n) (root (P n)) M γ η).card:ℝ) /
          ((P n).σ/root (P n))) atTop (𝓝 0) := by
  obtain ⟨h₁,h₂,h₃⟩ := eq_sharp hp (fun n => (hc n).1) (fun n => (hc n).2.1)
  refine ⟨h₁,h₂,h₃.congr ?_,?_⟩
  · intro n
    rw [integral_prod _ (hc n).1.est]
    rfl
  intro M γ hM hγ hγ'
  constructor
  · have hh := (frequency_limit (regime hp) hc hM hγ hγ').div_const (M/2)
    rw [div_self (by positivity : M/2 ≠ 0)] at hh
    apply hh.congr'
    filter_upwards [(regime hp).large.eventually (eventually_gt_atTop 0)] with n hn
    have := (P n).hs
    unfold frequency
    field_simp
  · intro η hη
    apply (unusual_limit (regime hp) hc hM hγ hη).congr
    intro n
    rw [div_div_eq_mul_div]
    exact (mul_div_assoc _ _ _).symm

end Wits.Gaussian.Wide

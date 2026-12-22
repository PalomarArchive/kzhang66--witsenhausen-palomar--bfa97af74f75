/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageLower
public import Wits.StageReweight

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Stage
open Parameters TableBound Transfer Wide
set_option maxHeartbeats 1050000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}
variable {c s l o α ρ β R₀ : ℝ}
open Real (exp log arctan)
variable {f g : ℝ → ℝ}
variable {δ : ℝ} {G : Set ℝ} {C : Finset ℝ}
open Central

def scaledOpt (p : Parameters) (t : ℝ) := (changed p t).optimum / (changed p t).k^2
def nearOpt (P : ℕ → Parameters) (U H : ℕ → ℝ → ℝ) :=
  Tendsto (fun n => ((P n).cost (U n) (H n) - (P n).optimum)/(P n).k^2) atTop (𝓝 0)

theorem base_shift (hp : wideSource P) (t : ℝ) :
    Tendsto (fun n => scaledOpt (P n) t -
      Wits.Broad.mainTerm (8*log coef) (log (1/(P n).k)+t/2)) atTop (𝓝 (2/3)) := by
  have ht := stageexpansion (fast_scale (wide_changed hp t))
  simp only [residualCost,new_base] at ht
  exact ht
theorem scaled_le (hp : Admissible p.source S h) (t : ℝ) :
    scaledOpt p t ≤ energy p S + exp t * riskPart p S h := by
  have hc : (changed p t).optimum ≤ (changed p t).cost S h :=
    cost_lower (changed p t).Kpos hp
  apply le_trans (div_le_div_of_nonneg_right hc (changed p t).Kpos.le)
  rw [actual_fee,riskPart,new_K,div_div_eq_mul_div]
  change energy p S + (∫ q, squareErr S h q ∂p.source.prod noise)*exp t/p.k^2 ≤ _
  rw [mul_comm _ (exp t),mul_div_assoc]
  exact le_rfl

theorem scaled_zero (p : Parameters) : scaledOpt p 0 = p.optimum / p.k^2 := by
  have he : changed p 0 = p := by simp [changed]
  rw [scaledOpt,he]

theorem stagesplit (hp : wideSource P) (ha : ∀ n, Admissible (P n).source (U n) (H n))
    (ho : nearOpt P U H) :
    Tendsto (fun n => riskPart (P n) (U n) (H n)) atTop (𝓝 (2/3)) ∧
    Tendsto (fun n => energy (P n) (U n)-baseline (P n)) atTop (𝓝 0) := by
  have hg := fast_scale hp
  have hd : Tendsto (fun n => log (1/(P n).k)) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hg.large).congr' hg.eq
  refine Wits.Broad.split_from_expansion (fun t n => scaledOpt (P n) t)
    (fun n => energy (P n) (U n)) (fun n => riskPart (P n) (U n) (H n))
    _ _ hd (base_shift hp) ?_ (fun t n => scaled_le (ha n) t)
  apply Tendsto.congr _ ho
  intro n
  simp only [sub_div,actual_fee,scaled_zero]

theorem theorem_3_5 (hp : wideSource P) :
    Tendsto (fun n => (P n).optimum/(P n).k^2-baseline (P n)) atTop (𝓝 (2/3)) ∧
    ∀ U H : ℕ → ℝ → ℝ, (∀ n, Admissible (P n).source (U n) (H n)) → nearOpt P U H →
      Tendsto (fun n => (∫ x, (U n x-x)^2 ∂(P n).source)-baseline (P n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (∫ q, squareErr (U n) (H n) q ∂(P n).source.prod noise)/(P n).k^2)
        atTop (𝓝 (2/3)) :=
  ⟨stageexpansion (fast_scale hp),fun _ _ ha ho => (stagesplit hp ha ho).symm⟩

end Wits.Gaussian.Stage

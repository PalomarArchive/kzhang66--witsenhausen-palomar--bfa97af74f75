/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageSplit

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

theorem near_cost (hp : wideSource P) (ho : nearOpt P U H) :
    Tendsto (fun n => (P n).cost (U n) (H n)/(P n).k^2 - baseline (P n)) atTop (𝓝 (2/3)) := by
  have ht := (show Tendsto (fun n => ((P n).cost (U n) (H n)-(P n).optimum)/(P n).k^2)
    atTop (𝓝 0) from ho).add (stageexpansion (fast_scale hp))
  simpa only [residualCost,zero_add,sub_div,sub_add_sub_cancel] using ht

theorem discounted (hp : wideSource P) (ha : ∀ n, Admissible (P n).source (U n) (H n))
    (ho : nearOpt P U H) (hη : 0 < η) :
    Tendsto (fun n => fee (P n) (U n) (H n) (Wide.root (P n)) 0 η - baseline (P n))
      atTop (𝓝 (2/3)) := by
  have ht := lower_stage (fast_scale hp) hη ha 0
  rw [add_zero,mul_one] at ht
  apply tendsto_order.mpr
  refine ⟨ht,fun r hr => ?_⟩
  filter_upwards [(near_cost hp ho).eventually (gt_mem_nhds hr)] with n hn
  rw [fee_zero]
  linarith [risk_nn (P n) (U n) (H n) (Wide.root (P n)) η]

theorem outside_zero (hp : wideSource P) (ha : ∀ n, Admissible (P n).source (U n) (H n))
    (ho : nearOpt P U H) (hη : 0 < η) :
    Tendsto (fun n => outsidePart (P n) (U n) (H n) (Wide.root (P n)) η)
      atTop (𝓝 0) := by
  have ht := ((near_cost hp ho).sub (discounted hp ha ho hη)).const_mul 2
  rw [sub_self,mul_zero] at ht
  apply ht.congr
  intro n
  rw [fee_zero]
  ring

theorem corollary_3_6 (hp : wideSource P) (ha : ∀ n, Admissible (P n).source (U n) (H n))
    (ho : nearOpt P U H) (hη : 0 < η) :
    Tendsto (fun n =>
      (∫ q in {q : ℝ × ℝ | η < |(|q.2|/(2*√(log (1/(P n).k)))-1)|},
        squareErr (U n) (H n) q ∂(P n).source.prod noise) /
      (∫ q, squareErr (U n) (H n) q ∂(P n).source.prod noise))
      atTop (𝓝 0) := by
  have ht := (outside_zero hp ha ho hη).div (stagesplit hp ha ho).1
    (by norm_num : (2:ℝ)/3 ≠ 0)
  rw [zero_div] at ht
  apply ht.congr
  intro n
  rw [Pi.div_apply,outsidePart,riskPart,div_div_div_cancel_right₀ (P n).Kpos.ne']
  rfl

end Wits.Gaussian.Stage

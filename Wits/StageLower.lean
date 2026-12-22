/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageDebit
public import Wits.StageObjective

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

theorem lower_stage (hg : Scale P A) (hη : 0 < η)
    (hp : ∀ n, Admissible (P n).source (U n) (H n)) (t : ℝ) :
    lowerAt (fun n => fee (P n) (U n) (H n) (A n) t η-baseline (P n)) (2/3*(1+t)) := by
  intro r hr
  obtain ⟨c,hc,hc'⟩ := exists_between (by linarith : (3:ℝ)/2*r < 1+t)
  obtain ⟨α,hα⟩ := placed hη hc'
  filter_upwards [hg.large.eventually hα,hg.eq,hg.large.eventually (wide_enough c),
    (debit_limit hg c).eventually (gt_mem_nhds (by linarith : 0 < 2*c/3-r))]
    with n hl he hw hd
  have ht := bill_bound (hp n) he (hl _ (hp n).recv)
  rw [baseline_eq he]
  rw [hw.2.2.2.2] at ht
  unfold span at *
  linarith

theorem risk_nn (p : Parameters) (S h : ℝ → ℝ) (a η : ℝ) :
    0 ≤ outsidePart p S h a η :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) p.Kpos.le

theorem actual_fee (p : Parameters) (S h : ℝ → ℝ) :
    p.cost S h/p.k^2 = energy p S+ riskPart p S h := by
  rw [cost,J,add_div,mul_div_cancel_left₀ _ p.Kpos.ne']
  rfl
theorem fee_zero (p : Parameters) (S h : ℝ → ℝ) (a η : ℝ) :
    fee p S h a 0 η = p.cost S h/p.k^2 - outsidePart p S h a η/2 := by
  rw [fee,actual_fee,Real.exp_zero,one_mul]
  ring

theorem stageexpansion (hg : Scale P A) :
    Tendsto (fun n => residualCost (P n)) atTop (𝓝 (2/3)) := by
  choose T ht using fun n => Gain.canonical_exists (P n)
  refine tendsto_order.mpr ⟨?_,upper_stage hg⟩
  intro r hr
  filter_upwards [lower_stage hg zero_lt_one (fun n => (ht n).1) 0 r
    (by simpa using hr)] with n hn
  rw [fee_zero,(ht n).2.1] at hn
  unfold residualCost
  linarith [risk_nn (P n) (T n) ((P n).fit (T n)) (A n) 1]

end Wits.Gaussian.Stage

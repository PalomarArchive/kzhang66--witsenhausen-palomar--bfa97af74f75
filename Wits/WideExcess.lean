/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideCorollary
public import Wits.SharpContact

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

def excess (p : Parameters) (T : ℝ → ℝ) (a x : ℝ) :=
  Remote.score p T (p.fit T) (p.σ*x)/(p.k^2*a^2)+roof (x,move p T a x)-4

theorem excess_int (ht : T ∈ p.canonical) (a : ℝ) :
    Integrable (excess p T a) noise ∧ (∫ z, excess p T a z ∂noise) =
      amount p T (p.fit T) a + expect (move p T a) roof - 4 := by
  obtain ⟨hi,he⟩ := Resolution.scaled_cost ht.1
  have hj := test_int roof_test (move_meas ht.1.sig a p)
  have hh : Integrable (fun z => Remote.score p T (p.fit T) (p.σ*z)/(p.k^2*a^2)+
      roof (z,move p T a z)) noise := (hi.div_const _).add hj
  refine ⟨hh.sub (integrable_const _),?_⟩
  unfold excess
  rw [integral_sub hh (integrable_const _),integral_add (hi.div_const _) hj,integral_div,he,
    integral_const,probReal_univ,one_smul]
  rfl

theorem excess_bounds (p : Parameters) (T : ℝ → ℝ) (a x : ℝ) :
    0 ≤ excess p T a x ∧ move p T a x ^ 2-4 ≤ excess p T a x ∧
    R (p.fit T) (T (p.σ*x))/(p.k^2*a^2) ≤ excess p T a x := by
  have hr := R_nn (p.fit T) (T (p.σ*x))
  have he : excess p T a x = move p T a x^2 +
      R (p.fit T) (T (p.σ*x))/(p.k^2*a^2)+roof (x,move p T a x)-4 := by
    unfold excess Remote.score row move
    rw [add_div,mul_div_mul_left _ _ p.Kpos.ne',div_pow]
  rw [he]
  have h : 4 - move p T a x^2 ≤ roof (x,move p T a x) := le_max_left _ _
  have := roof_test.nn (x,move p T a x)
  have := div_nonneg hr (by positivity : 0 ≤ p.k^2*a^2)
  constructor
  · linarith
  constructor <;>linarith

theorem canon_run (hg : Regime P A) (hc : ∀ n, U n ∈ (P n).canonical) :
    Competitive P A U (fun n => (P n).fit (U n)) :=
  optimal_run hg (fun n => (hc n).1) (fun n => (hc n).2.1)

theorem excess_limit (hg : Regime P A) (hc : ∀ n, U n ∈ (P n).canonical) :
    Tendsto (fun n => ∫ z, excess (P n) (U n) (A n) z ∂noise) atTop (𝓝 0) := by
  have h := canon_run hg hc
  have hh := (((leading h).1.add (saturation h)).sub_const 4)
  rw [roof_mean,show (4:ℝ)/3+8/3-4=0 by norm_num] at hh
  exact hh.congr (fun n => (excess_int (hc n) _).2.symm)
end Wits.Gaussian.Wide

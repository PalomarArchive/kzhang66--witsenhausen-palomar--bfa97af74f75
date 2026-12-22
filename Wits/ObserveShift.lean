/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveChange
public import Wits.GainChange
public import Wits.Moments

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {p : Parameters} {S T h d : ℝ → ℝ}

def toll (p : Parameters) (T : ℝ → ℝ) (x u : ℝ) :=
  row (p.k^2) (R (p.fit T)) x u-row (p.k^2) (R (p.fit T)) x (T x)
def err (h : ℝ → ℝ) (u v z : ℝ) := (u-v)^2+(h (u+z)-h (v+z))^2
def bill (h : ℝ → ℝ) (u v : ℝ) := ∫ z, err h u v z ∂noise
def H (p : Parameters) := 8+8*p.σ

theorem H_min (p : Parameters) : 8 ≤ H p := by unfold H;linarith [p.hs]
theorem toll_nn (ht : T ∈ p.canonical) (x u : ℝ) : 0 ≤ toll p T x u :=
  sub_nonneg.mpr ((Remote.canonical_policy ht).opt x u)
theorem toll_total (ha : Admissible p.source S (p.fit T)) (ht : T ∈ p.canonical) :
    Integrable (fun x => toll p T x (S x)) p.source ∧
    (∫ x, toll p T x (S x) ∂p.source) = delta p S (p.fit T) := by
  have h1 := row_int ha (p.k^2)
  have h2 := row_int ht.1 (p.k^2)
  refine ⟨h1.sub h2,?_⟩
  unfold toll delta
  rw [integral_sub h1 h2,←J_row ha,←J_row ht.1,←ht.2.1]
  rfl

theorem bill_total (ha : Admissible p.source S (p.fit T)) (ht : T ∈ p.canonical) :
    Integrable (fun x => bill (p.fit T) (S x) (T x)) p.source ∧
    (∫ x, bill (p.fit T) (S x) (T x) ∂p.source) = p.mse S (p.fit T) T (p.fit T) := by
  have hi := p.loss2_int ha ht.1
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm⟩

theorem far_penalty (ht : T ∈ p.canonical) {x u : ℝ}
    (hu : H p*(1+|x|) < |u|) :
    p.k^2*u^2/4 + R (p.fit T) u ≤ toll p T x u ∧
      row (p.k^2) (R (p.fit T)) x (T x) ≤ p.k^2*u^2/4 := by
  have h0 := p.row_envelope ht.1 ht.2.1 ((Remote.canonical_policy ht).opt x)
  have he : 8*|x|+8*p.σ < |u| := by
    unfold H at hu;linarith [mul_nonneg p.hs.le (abs_nonneg x)]
  have h1 : 64*x^2 ≤ u^2 := by
    have hi := pow_le_pow_left₀ (by positivity : 0 ≤ 8*|x|) (by linarith [p.hs] : 8*|x| ≤ |u|) 2
    rw [mul_pow,sq_abs,sq_abs] at hi;linarith
  have h2 : 64*p.σ^2 ≤ u^2 := by
    have hi := pow_le_pow_left₀ (by have := p.hs;positivity : 0 ≤ 8*p.σ)
      (by linarith [abs_nonneg x] : 8*p.σ ≤ |u|) 2
    rw [sq_abs] at hi;linarith
  have h3 : row (p.k^2) (R (p.fit T)) x (T x) ≤ p.k^2*u^2/8 := by
    apply h0.trans
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ p.Kpos.le
    linarith [sq_nonneg u]
  constructor
  · have h4 : u^2/2 ≤ (u-x)^2 := by linarith [sq_nonneg (u-4*x),sq_nonneg u,h1]
    unfold toll
    unfold row at *
    linarith only [mul_le_mul_of_nonneg_left h4 p.Kpos.le,h3,mul_nonneg p.Kpos.le (sq_nonneg u)]
  linarith [mul_nonneg p.Kpos.le (sq_nonneg u)]

end Wits.Gaussian.Observe

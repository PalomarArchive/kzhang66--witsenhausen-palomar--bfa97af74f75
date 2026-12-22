/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageMargin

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

def price (a t : ℝ) := exp t / K a
def rate (α : ℝ) := 6*(1-4*α)
theorem price_pos (a t : ℝ) : 0 < price a t :=
  div_pos (Real.exp_pos _) (Real.exp_pos _)
theorem rate_pos (hα : α < 1/16) : 0 < rate α := by unfold rate;linarith

theorem bell_floor (hd : d < b) (hl : (1-α)*b ≤ d) :
    bell (b/2) * (exp 1*((b-d)*((2-α)*b)/8)) ≤ bell (d/2) := by
  have ht := Real.add_one_le_exp ((b^2-d^2)/8-1)
  rw [sub_add_cancel,Real.exp_sub,le_div_iff₀ (Real.exp_pos 1)] at ht
  have h1 : exp 1*((b-d)*((2-α)*b)/8) ≤ exp ((b^2-d^2)/8) := by
    rw [mul_comm]
    apply le_trans _ ht
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hl)]
  apply le_trans (mul_le_mul_of_nonneg_left h1 (Resolution.bell_pos _).le)
  rw [normal,normal,mul_assoc,← Real.exp_add]
  exact le_of_eq (by ring_nf)

theorem pressure (ha : 0 < a) (hb : b^2 = span a c) (hb' : 0 < b) (hd : d < b)
    (h1 : (4-α)*a ≤ d) (h2 : (1-α)*b ≤ d) (h3 : (1-α)*Real.pi ≤ area d α)
    (ha' : α < 1/16) (hm : 1 < margin t c α) :
    b*(b-d) ≤ rate α * (price a t * (d * bell (d/2) * exp (-(α^2)/2)*area d α)) := by
  have h4 : 0 < 4-α := by linarith
  have h5 : 0 < 2-α := by linarith
  have h6 : 0 < 1-α := by linarith
  have h7 := sub_pos.mpr hd
  have hh := price_pos a t
  have hg := rate_pos ha'
  have hx := Resolution.bell_pos (b/2)
  calc
    _ ≤ margin t c α * (b*(b-d)) := le_mul_of_one_le_left (by positivity) hm.le
    _ = rate α * (price a t * ((4-α)*a *
        (bell (b/2) * (exp 1*((b-d)*((2-α)*b)/8))) * exp (-(α^2)/2) * ((1-α)*Real.pi))) := by
      have he := (div_eq_div_iff (show K a ≠ 0 from (Real.exp_pos _).ne')
        (by positivity : 6*a ≠ 0)).mp (mass_exact ha hb)
      unfold margin price rate
      have hk : 0 < K a := Real.exp_pos _
      rw [div_mul_eq_mul_div (exp t) (K a),← mul_div_assoc _ _ (K a),eq_div_iff hk.ne']
      linear_combination -((1-4*α)*exp t*(4-α)*exp (-(α^2)/2)*(1-α)*exp 1*(2-α)*b*(b-d)/8)*he
    _ ≤ _ := by
      have hb1 := bell_floor hd h2
      have h8 := Resolution.bell_pos (d/2)
      have h9 := (mul_pos h4 ha).trans_le h1
      gcongr

end Wits.Gaussian.Stage

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpContact

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}
open Central
variable {i : Bool} {c : jumps T} {C : Finset (jumps T)} {r e b : ℝ}

def triangle (a b c x : ℝ) := max 0 (a-b*|x-c|)

theorem triangle_area {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (c : ℝ) :
    Integrable (triangle a b c) ∧ (∫ x, triangle a b c x) = a^2/b := by
  have hc : Continuous (triangle a b c) := by unfold triangle;fun_prop
  have h0 : 0 ≤ a/b := div_nonneg ha hb.le
  have hn (x : ℝ) (hx : x ∉ Icc (c-a/b) (c+a/b)) : triangle a b c x = 0 := by
    rw [triangle,max_eq_left]
    have h : a/b ≤ |x-c| := le_of_not_gt fun h => hx
      ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩
    linarith [(div_le_iff₀ hb).mp h]
  refine ⟨hc.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc hn),?_⟩
  have h1 : (∫ x in c-a/b..c, triangle a b c x) = ∫ x in c-a/b..c, (a-b*c)+b*x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : c-a/b ≤ c)]
    intro x hx
    have he : b*(c-x) ≤ a := by
      rw [mul_comm,← le_div_iff₀ hb];linarith [hx.1]
    rw [triangle,abs_of_nonpos (sub_nonpos.mpr hx.2),max_eq_right (by linarith)]
    ring
  have h2 : (∫ x in c..c+a/b, triangle a b c x) = ∫ x in c..c+a/b, (a+b*c)-b*x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : c ≤ c+a/b)]
    intro x hx
    have he : b*(x-c) ≤ a := by
      rw [mul_comm,← le_div_iff₀ hb];linarith [hx.2]
    rw [triangle,abs_of_nonneg (sub_nonneg.mpr hx.1),max_eq_right (by linarith)]
    ring
  have hi : Continuous (fun x : ℝ => b*x) := by fun_prop
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hn,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : c-a/b ≤ c+a/b),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ c)
      (hc.intervalIntegrable c _),h1,h2,
    intervalIntegral.integral_add intervalIntegrable_const (hi.intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const (hi.intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_id,integral_id]
  field_simp
  ring

end Wits.Gaussian.Sharp

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideOverlap

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 3000000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}

def riskFinite (h : ℝ → ℝ) (u : ℝ) :=
  Integrable (fun z => (u-h (u+z))^2) noise

theorem overlap_ordered (hh : Measurable h) (ha : riskFinite h a) (hb : riskFinite h b)
    (hab : a ≤ b) : (b-a)^2*TableBound.Q ((b-a)/2) ≤ R h a + R h b := by
  have hi := translated_int a hh ha
  have hj := translated_int b hh hb
  rw [translated a hh,translated b hh,← integral_add hi hj]
  rw [show (b-a)^2*TableBound.Q ((b-a)/2) =
      ((a-b)^2/2)*(2*TableBound.Q ((b-a)/2)) by ring,← common_eq hab,← integral_const_mul]
  apply integral_mono ((common_int a b).const_mul _) (hi.add hj)
  intro y
  have hp : 0 ≤ common a b y := le_min (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  apply (mul_le_mul_of_nonneg_right (Wits.Broad.overlap_point a b (h y)) hp).trans
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))

theorem overlap (hh : Measurable h) (ha : riskFinite h a) (hb : riskFinite h b) :
    |a-b|^2*TableBound.Q (|a-b|/2) ≤ R h a + R h b := by
  rcases le_total a b with ht|ht
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)]
    exact overlap_ordered hh ha hb ht
  rw [abs_of_nonneg (sub_nonneg.mpr ht),add_comm]
  exact overlap_ordered hh hb ha ht

theorem mills_lower (y : ℝ) : y*bell y ≤ (1+y^2)*TableBound.Q y := by
  have hi := (noise_int 2).integrableOn (s := Ici y)
  have hj := (Remote.centered_noise.1.const_mul (2*y)).integrableOn (s := Ici y)
  have hh := Resolution.tail_two y
  rw [integral_sub hi (integrable_const _),setIntegral_const,smul_eq_mul,mul_one] at hh
  have h : 0 ≤ ∫ z in Ici y, z^2-2*y*z+y^2 ∂noise :=
    integral_nonneg (fun z => by dsimp; linarith only [sq_nonneg (z-y)])
  have hk : IntegrableOn (fun z => z^2-2*y*z) (Ici y) noise := hi.sub hj
  rw [integral_add hk (integrable_const _),integral_sub hi hj,integral_const_mul,
    moment_tail,setIntegral_const,smul_eq_mul] at h
  unfold TableBound.Q
  linarith
end Wits.Gaussian.Wide

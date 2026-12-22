/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11SpikeExpansion

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace Spike
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S H G : ℝ → ℝ} {E : ℕ → Set ℝ} {s v w d L : ℝ}
def effort (μ : Measure ℝ) (T : ℝ → ℝ) := ∫ x, (T x-x)^2 ∂μ

theorem effort_spread (hx : Integrable (fun x => x^2) μ) (hs : Finite μ S)
    (hi : MeasurableSet I) (s d : ℝ) :
    gap (fun v => effort μ (put S I v)) s d = μ.real I * (2*d^2) := by
  have hm (v) : Integrable (fun x => (put S I v x - x)^2) μ :=
    (put_finite hs hi v).difference (T := id) ⟨measurable_id,hx⟩
  have h12 : Integrable (fun x => (put S I (s+d) x - x)^2 + (put S I (s-d) x - x)^2) μ :=
    (hm _).add (hm _)
  simp only [gap,effort]
  rw [← integral_add (hm _) (hm _),← integral_const_mul,
    ← integral_sub h12 ((hm s).const_mul 2),
    ← smul_eq_mul,← integral_indicator_const _ hi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hh : x ∈ I
  · simp only [put_in hh,indicator_of_mem hh]
    ring
  simp only [put_out hh,indicator_of_notMem hh]
  ring

theorem split_price (μ : Measure ℝ) (K : ℝ) (S : ℝ → ℝ) :
    reduced μ K S = K * effort μ S + error μ S := by
  simp [reduced,error,J,effort]

theorem reduced_spread (hx : Integrable (fun x => x^2) μ) (hs : Finite μ S)
    (hi : MeasurableSet I) (K s d : ℝ) :
    gap (fun v => reduced μ K (put S I v)) s d =
    K * (μ.real I * (2*d^2)) + gap (profile μ S I) s d := by
  rw [← effort_spread hx hs hi s d]
  simp only [gap,split_price,profile]
  ring

def size (s L : ℝ) := 4*s^2 + 4*L^2 + 1

theorem size_pos (s L : ℝ) : 0 < size s L := by unfold size;positivity

theorem change_upper (hs : Finite μ S) (hi : MeasurableSet I) (hb : ∀ x ∈ I, |S x| ≤ L)
    (v : ℝ) : changeSq μ S (put S I v) ≤ μ.real I * (2*v^2 + 2*L^2) := by
  unfold changeSq
  rw [← smul_eq_mul,← integral_indicator_const _ hi]
  apply integral_mono ((put_finite hs hi v).difference hs)
    ((integrable_const _).indicator hi)
  intro x
  by_cases hh : x ∈ I
  · simp only [put_in hh,indicator_of_mem hh]
    have h := pow_le_pow_left₀ (abs_nonneg _) (hb x hh) 2
    rw [sq_abs] at h
    linarith [sq_nonneg (v + S x)]
  simp [put_out hh,indicator_of_notMem hh]

theorem radius (hs : Finite μ S) (hi : MeasurableSet I) (hb : ∀ x ∈ I, |S x| ≤ L)
    (s d v : ℝ) (hv : v = s+d ∨ v = s-d ∨ v = s) :
    changeSq μ S (put S I v) ≤ μ.real I * (size s L + 4*d^2) := by
  apply (change_upper hs hi hb v).trans
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  unfold size
  rcases hv with h|h|h <;> rw [h] <;> linarith [sq_nonneg (s-d),sq_nonneg (s+d),sq_nonneg s,
    sq_nonneg d,sq_nonneg L]

end Spike

end Wits.Gaussian.V11

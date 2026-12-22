/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11SpikeBasic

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
open scoped NNReal

theorem linear_trial (hx : Integrable (fun x => x^2) μ) (hs : Finite μ S) :
    error μ S < 1 := by
  let v := ∫ x, S x^2 ∂μ
  have hv : 0 ≤ v := integral_nonneg (fun _ => sq_nonneg _)
  let c := shrink v
  have hc : |c| ≤ 2 := by
    unfold c shrink
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith
  apply (error_le hx hs (linear_moderate hc)).trans_lt
  simp_rw [R_linear]
  rw [integral_add (hs.sq.const_mul _) (integrable_const _),integral_const_mul]
  simp only [integral_const]
  simp
  change (1-c)^2*v+c^2 < 1
  have he : (1-c)^2*v+c^2 = c := by
    have h0 : 0 < 1+v := by positivity
    unfold c shrink
    field_simp
    ring
  rw [he]
  unfold c shrink
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem broad_gaussian (hc : Moderate h) (he : ∀ x, R h x = c) (v : ℝ≥0) (hv : v ≠ 0) :
    shrink v ≤ c := by
  have hx := variance hv
  have hs : Finite (gaussianReal 0 v) id := ⟨measurable_id,hx.1⟩
  have hm := error_le hx.1 hs hc
  rw [error_row hx.1 hs] at hm
  have hu : fitLaw (gaussianReal 0 v) id = fun y => shrink v * y := by
    unfold fitLaw
    rw [Measure.map_id]
    exact funext (normal_posterior v hv)
  simp_rw [hu,he,R_linear,id_eq] at hm
  rw [integral_add (hx.1.const_mul _) (integrable_const _),integral_const_mul,hx.2] at hm
  simp at hm
  apply le_trans _ hm
  apply le_of_eq
  have h0 : 0 < 1+(v:ℝ) := by positivity
  unfold shrink
  field_simp
  ring

theorem not_constant (hx : Integrable (fun x => x^2) μ) (hs : Finite μ S) :
    ¬ ∃ c, ∀ x, R (fitLaw μ S) x = c := by
  rintro ⟨c,hc⟩
  have hl := linear_trial hx hs
  rw [error_row hx hs] at hl
  simp_rw [hc] at hl
  simp at hl
  have h1 : 0 < 1-c := sub_pos.mpr hl
  let v : ℝ≥0 := ⟨(1-c)⁻¹,by positivity⟩
  have hv : 0 < v := by change 0 < (1-c)⁻¹;positivity
  have hb := broad_gaussian hs.posterior hc v hv.ne'
  change (1-c)⁻¹ / (1+(1-c)⁻¹) ≤ c at hb
  have h2 : 0 < 1+(1-c)⁻¹ := by positivity
  rw [div_le_iff₀ h2] at hb
  linarith [inv_mul_cancel₀ h1.ne']

theorem concave_nonneg_const (h0 : ∀ x, 0 ≤ F x)
    (hh : ∀ x d, F (x+d) + F (x-d) ≤ 2 * F x) (a b : ℝ) : F b ≤ F a := by
  by_contra! h
  have h1 (n : ℕ) : ∃ t, F t ≤ F a - (n:ℝ)*(F b-F a) := by
    induction n with
    | zero => exact ⟨a,by simp⟩
    | succ n ih =>
      obtain ⟨t,ht⟩ := ih
      have h2 := hh t (b-t)
      rw [add_sub_cancel] at h2
      refine ⟨t-(b-t),?_⟩
      push_cast
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr h.le)]
  obtain ⟨n,hn⟩ := exists_nat_gt (F a / (F b-F a))
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hn
  obtain ⟨t,ht⟩ := h1 n
  linarith [h0 t]

theorem positive_gap (hx : Integrable (fun x => x^2) μ) (hs : Finite μ S) :
    ∃ s d, 2 * R (fitLaw μ S) s < R (fitLaw μ S) (s+d) + R (fitLaw μ S) (s-d) := by
  by_contra! hn
  have h := concave_nonneg_const (R_nn _) hn
  exact not_constant hx hs ⟨_,fun x => le_antisymm (h 0 x) (h x 0)⟩
end Spike

end Wits.Gaussian.V11

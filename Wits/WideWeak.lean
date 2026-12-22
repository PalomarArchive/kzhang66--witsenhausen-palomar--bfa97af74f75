/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideTrim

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

theorem expect_int {e : ℝ → ℝ} (he : Measurable e)
    (hf : Continuous F) (hb : ∀ q, |F q| ≤ B) :
    Integrable (fun x => F (x,e x)) noise := by
  have hm : Measurable (fun x => F (x,e x)) :=
    hf.measurable.comp (measurable_id.prodMk he)
  exact (integrable_const B).mono' hm.aestronglyMeasurable
    (.of_forall fun x => (Real.norm_eq_abs _).le.trans (hb _))

theorem weak_lower (hp : Competitive P A U H) (hf : Continuous F)
    (hn : ∀ q, 0 ≤ F q) (hb : ∀ q, F q ≤ B) :
    lowerAt (fun n => expect (errors P A U n) F) (∫ q, F q ∂product) := by
  intro r hr
  obtain ⟨m,hm⟩ := ((trim_limit hf hn hb).eventually (lt_mem_nhds hr)).exists
  have ht := trim_test hf hn hb m
  have h := under_roof hp ht (Nat.cast_nonneg m) (fun _ => min_le_right _ _)
  filter_upwards [h.eventually (lt_mem_nhds hm)] with n h'
  apply h'.trans_le
  exact integral_mono (test_int ht (error_meas hp n)) (expect_int (error_meas hp n) hf
    (B := B) (fun q => (abs_of_nonneg (hn q)).le.trans (hb q))) (fun x => min_le_left _ _)

theorem weak (hp : Competitive P A U H) (hf : Continuous F) (hb : ∀ q, |F q| ≤ B) :
    Tendsto (fun n => expect (errors P A U n) F) atTop (𝓝 (∫ q, F q ∂product)) := by
  let f := fun q => B+F q
  let g := fun q => B-F q
  have hf₁ : lowerAt (fun n => expect (errors P A U n) f) (∫ q, f q ∂product) :=
    weak_lower hp (continuous_const.add hf)
      (fun q => by unfold f;linarith [(abs_le.mp (hb q)).1])
      (B := 2*B) (fun q => by unfold f;linarith [(abs_le.mp (hb q)).2])
  have hf₂ : lowerAt (fun n => expect (errors P A U n) g) (∫ q, g q ∂product) :=
    weak_lower hp (continuous_const.sub hf)
      (fun q => by unfold g;linarith [(abs_le.mp (hb q)).2])
      (B := 2*B) (fun q => by unfold g;linarith [(abs_le.mp (hb q)).1])
  unfold f expect at hf₁
  unfold g expect at hf₂
  rw [integral_add (integrable_const _) (bounded_int product hf hb)] at hf₁
  rw [integral_sub (integrable_const _) (bounded_int product hf hb)] at hf₂
  simp only [integral_const,probReal_univ,one_smul] at hf₁ hf₂
  unfold expect
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [hf₁ (B+r) (by linarith)] with n hn
    rw [integral_add (integrable_const _) (expect_int (error_meas hp n) hf hb),integral_const,
      probReal_univ,one_smul] at hn
    exact lt_of_add_lt_add_left hn
  intro r hr
  filter_upwards [hf₂ (B-r) (by linarith)] with n hn
  rw [integral_sub (integrable_const _) (expect_int (error_meas hp n) hf hb),integral_const,
    probReal_univ,one_smul] at hn
  exact (sub_lt_sub_iff_left _).mp hn
end Wits.Gaussian.Wide

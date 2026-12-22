/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideProduct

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

theorem under_roof {c : ℝ} (hp : Competitive P A U H) (hf : Test F B) (hc : 0 ≤ c)
    (hF : ∀ q, F q ≤ c*roof q) :
    Tendsto (fun n => expect (errors P A U n) F) atTop (𝓝 (∫ q, F q ∂product)) := by
  let G := fun q => c*roof q-F q
  have hg : Test G (c*4) := by
    have := hf.cont
    have := roof_test.cont
    refine ⟨by unfold G;fun_prop,by positivity,fun q => sub_nonneg.mpr (hF q),?_,?_⟩
    · exact fun q => (sub_le_self _ (hf.nn q)).trans
        (mul_le_mul_of_nonneg_left (roof_test.le q) hc)
    intro q hq
    simp [G,roof_test.off q hq,hf.off q hq]
  have he (n) : expect (errors P A U n) G =
      c*expect (errors P A U n) roof-expect (errors P A U n) F := by
    unfold expect G
    rw [integral_sub ((test_int roof_test (error_meas hp n)).const_mul c)
      (test_int hf (error_meas hp n)),integral_const_mul]
  have hh : target G = c*target roof-(∫ q, F q ∂product) := by
    rw [target_product hg,target_product roof_test]
    unfold G
    rw [integral_sub ((product_integrable roof_test).const_mul c)
      (product_integrable hf),integral_const_mul]
  have hu := capped hp hf
  rw [target_product hf] at hu
  apply tendsto_order.mpr
  refine ⟨?_,hu⟩
  intro r hr
  let v := ∫ q, F q ∂product
  have hv : r < v := hr
  have h1 := (saturation hp).const_mul c
  have h2 := capped hp hg
  rw [hh] at h2
  filter_upwards [h1.eventually (lt_mem_nhds (by linarith : c*target roof-(v-r)/2 < c*target roof)),
    h2 (c*target roof-v+(v-r)/2) (by change c*target roof-v < _; linarith)] with n h₁ h₂
  rw [he] at h₂
  linarith only [h₁,h₂]

end Wits.Gaussian.Wide

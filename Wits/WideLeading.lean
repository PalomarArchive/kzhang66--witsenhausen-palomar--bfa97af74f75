/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideTarget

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

theorem first_le (p : Parameters) (S h : ℝ → ℝ) (a : ℝ) :
    first p S a ≤ amount p S h a := by
  rw [(decompose p S h a).1]
  exact le_add_of_nonneg_right (decompose p S h a).2

theorem leading (hp : Competitive P A U H) :
    Tendsto (fun n => amount (P n) (U n) (H n) (A n)) atTop (𝓝 (4/3)) ∧
    Tendsto (fun n => first (P n) (U n) (A n)) atTop (𝓝 (4/3)) ∧
    Tendsto (fun n => second (P n) (U n) (H n) (A n)) atTop (𝓝 0) := by
  have h0 := capped hp roof_test
  rw [roof_mean] at h0
  have hl : lowerAt (fun n => first (P n) (U n) (A n)) (4/3) := by
    intro r hr
    filter_upwards [h0 (4-r) (by linarith)] with n hn
    exact (sub_lt_sub_iff_left 4).mp ((roof_bill (hp.adm n) (A n)).trans_lt hn)
  have h1 : Tendsto (fun n => first (P n) (U n) (A n)) atTop (𝓝 (4/3)) :=
    tendsto_order.mpr ⟨hl,fun r hr => (hp.cap r hr).mono
      fun n hn => (first_le _ _ _ _).trans_lt hn⟩
  have h2 : Tendsto (fun n => amount (P n) (U n) (H n) (A n)) atTop (𝓝 (4/3)) :=
    tendsto_order.mpr ⟨fun r hr => (hl r hr).mono
      (fun n hn => hn.trans_le (first_le _ _ _ _)),hp.cap⟩
  refine ⟨h2,h1,?_⟩
  have he := h2.sub h1
  rw [sub_self] at he
  apply he.congr'
  filter_upwards with n
  rw [(decompose _ _ _ _).1,add_sub_cancel_left]

theorem saturation (hp : Competitive P A U H) :
    Tendsto (fun n => expect (errors P A U n) roof) atTop (𝓝 (target roof)) := by
  apply tendsto_order.mpr
  refine ⟨?_,capped hp roof_test⟩
  intro r hr
  have hh := (leading hp).2.1.const_sub 4
  rw [show (4:ℝ)-4/3 = target roof by rw [roof_mean];norm_num] at hh
  filter_upwards [hh.eventually (lt_mem_nhds hr)] with n hn
  exact hn.trans_le (roof_bill (hp.adm n) (A n))
end Wits.Gaussian.Wide

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideRegime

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

def slab := Icc (-2:ℝ) 2
def mean (F : ℝ × ℝ → ℝ) := (∫ x, ∫ y in slab, F (x,y) ∂volume ∂noise)/4
theorem target_mean (hf : Test F B) : target F = mean F := by
  have hi := peak_int hf (by norm_num : |(0:ℝ)| ≤ 1)
  unfold target area mean
  unfold plane at *
  rw [integral_prod _ hi,noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [peak_zero hf]
  rw [integral_const_mul,smul_eq_mul]
  have hz (y : ℝ) (hy : y ∉ slab) : F (x,y) = 0 :=
    hf.off _ (lt_of_not_ge (fun h => hy (abs_le.mp h)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  rfl

def roof (q : ℝ × ℝ) := max (4-q.2^2) 0
theorem roof_test : Test roof 4 where
  cont := by unfold roof; fun_prop
  bound := by norm_num
  nn q := le_max_right _ _
  le q := max_le (sub_le_self _ (sq_nonneg _)) (by norm_num)
  off q h := max_eq_right (by nlinarith [sq_abs q.2])

theorem roof_mean : target roof = 8/3 := by
  have h (x : ℝ) : (∫ y in slab, roof (x,y)) = 32/3 := by
    have he : EqOn (fun y => roof (x,y)) (fun y => 4-y^2) slab := by
      intro y hy
      have h : |y| ≤ 2 := abs_le.mpr hy
      exact max_eq_left (by nlinarith [sq_abs y,pow_le_pow_left₀ (abs_nonneg _) h 2] : 0 ≤ 4-y^2)
    rw [setIntegral_congr_fun (show MeasurableSet slab from measurableSet_Icc) he,slab,integral_Icc_eq_integral_Ioc,
       ← intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2),
       intervalIntegral.integral_sub intervalIntegrable_const
         (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const,smul_eq_mul]
    have hh := ramp (-2) 2 0
    simp only [add_zero] at hh
    rw [hh]
    norm_num
  rw [target_mean roof_test,mean]
  simp_rw [h]
  norm_num

theorem roof_bill (hp : Admissible p.source S h) (a : ℝ) :
    4 - first p S a ≤ expect (move p S a) roof := by
  obtain ⟨hi,he⟩ := first_formula hp a
  have h' : Integrable (fun x => 4 - move p S a x ^ 2) noise := (integrable_const _).sub hi
  have hh := integral_mono h' (test_int roof_test (move_meas hp.sig a p))
    (fun _ => le_max_left _ _)
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,he] at hh
  exact hh
end Wits.Gaussian.Wide

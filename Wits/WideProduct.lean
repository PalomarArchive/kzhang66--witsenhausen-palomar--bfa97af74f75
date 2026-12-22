/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideLeading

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

def unif : Measure ℝ := ProbabilityTheory.cond volume slab
instance : IsProbabilityMeasure unif := by
  constructor
  simp only [unif,ProbabilityTheory.cond,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [slab,Real.volume_Icc]) measure_Icc_lt_top.ne
def product : Measure (ℝ × ℝ) := noise.prod unif
instance : IsProbabilityMeasure product := by unfold product; infer_instance

theorem bounded_int (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hf : Continuous F) (hb : ∀ q, |F q| ≤ B) : Integrable F μ := by
  exact (integrable_const B).mono' hf.aestronglyMeasurable
    (.of_forall fun q => (Real.norm_eq_abs _).le.trans (hb q))

theorem law_mean (hf : Continuous F) (hb : ∀ q, |F q| ≤ B) :
    (∫ q, F q ∂product) = mean F := by
  have hi := bounded_int product hf hb
  unfold product at *
  rw [integral_prod _ hi,mean,← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [unif,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    slab,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num)]
  ring

theorem target_product (hf : Test F B) : target F = ∫ q, F q ∂product := by
  rw [target_mean hf]
  exact (law_mean hf.cont (B := B) (fun q => by
    rw [abs_of_nonneg (hf.nn q)];exact hf.le q)).symm

theorem product_integrable (hf : Test F B) : Integrable F product :=
  bounded_int product hf.cont (B := B) (fun q => by rw [abs_of_nonneg (hf.nn q)];exact hf.le q)

theorem unif_inside : ∀ᵐ x ∂unif, |x| < 2 := by
  unfold unif ProbabilityTheory.cond
  apply Measure.ae_smul_measure
  have ha (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c := by simp [ae_iff]
  filter_upwards [ae_restrict_mem (show MeasurableSet slab from measurableSet_Icc),
    ae_restrict_of_ae (ha 2),
    ae_restrict_of_ae (ha (-2))] with x hx h1 h2
  exact abs_lt.mpr ⟨lt_of_le_of_ne hx.1 (Ne.symm h2),lt_of_le_of_ne hx.2 h1⟩
end Wits.Gaussian.Wide

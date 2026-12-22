/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageCap
public import Wits.StageApart
public import Wits.Tails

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

def away (a η : ℝ) := {z : ℝ | η < |(|z|/(2*a)-1)|}
def weight (a η z : ℝ) := 1-(away a η).indicator (fun _ => (1:ℝ)/2) z
def charge (h : ℝ → ℝ) (a η u z : ℝ) := err h u z * weight a η z
def down (h : ℝ → ℝ) (a η u : ℝ) := ∫ z in Iic 0, charge h a η u z ∂noise
def up (h : ℝ → ℝ) (a η u : ℝ) := ∫ z in Ioi 0, charge h a η u z ∂noise
def localCost (h : ℝ → ℝ) (a η u : ℝ) := ∫ z, charge h a η u z ∂noise

theorem away_meas (a η : ℝ) : MeasurableSet (away a η) :=
  measurableSet_lt measurable_const (by fun_prop)
theorem weight_meas (a η : ℝ) : Measurable (weight a η) :=
  measurable_const.sub (measurable_const.indicator (away_meas _ _))
theorem weight_range (a η z : ℝ) : 1/2 ≤ weight a η z ∧ weight a η z ≤ 1 := by
  by_cases hz : z ∈ away a η <;> norm_num [weight,hz]
theorem weight_one (h : z ∉ away a η) : weight a η z = 1 := by simp [weight,h]

theorem err_int (hh : Measurable h) (hu : riskFinite h u) (a η : ℝ) :
    Integrable (charge h a η u) noise := by
  have hm : Measurable (err h u) :=
    (measurable_const.sub (hh.comp (measurable_const.add measurable_id))).pow_const 2
  apply Integrable.mono' (show Integrable (err h u) noise from hu)
    (hm.mul (weight_meas a η)).aestronglyMeasurable
  filter_upwards with z
  have hw := weight_range a η z
  have hp : 0 ≤ err h u z := sq_nonneg _
  change ‖charge h a η u z‖ ≤ err h u z
  rw [Real.norm_eq_abs,charge,abs_of_nonneg (mul_nonneg hp (by linarith))]
  exact mul_le_of_le_one_right hp hw.2

theorem charge_nn (h : ℝ → ℝ) (a η u z : ℝ) : 0 ≤ charge h a η u z :=
  mul_nonneg (sq_nonneg _) ((by norm_num : (0:ℝ) ≤ 1/2).trans (weight_range a η z).1)

theorem local_split (hh : Measurable h) (hu : riskFinite h u) (a η : ℝ) :
    localCost h a η u = down h a η u + up h a η u ∧
      0 ≤ down h a η u ∧ 0 ≤ up h a η u ∧ R h u / 2 ≤ localCost h a η u := by
  have hi := err_int hh hu a η
  refine ⟨?_,integral_nonneg (charge_nn _ _ _ _),integral_nonneg (charge_nn _ _ _ _),?_⟩
  · have he := integral_add_compl (s := Iic (0:ℝ)) measurableSet_Iic hi
    rw [compl_Iic] at he
    exact he.symm
  change (∫ z, err h u z ∂noise)/2 ≤ _
  rw [← integral_div]
  apply integral_mono ((show Integrable (err h u) noise from hu).div_const _) hi
  intro z
  exact (show err h u z / 2 = err h u z * (1/2) by ring).trans_le
    (mul_le_mul_of_nonneg_left (weight_range _ _ _).1 (sq_nonneg _))

theorem density_int {ν : ℝ → ℝ} (hi : Integrable ν noise) :
    Integrable (fun z => ν z * bell z) := by
  rw [noise,gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun x => ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  refine .of_forall fun y => ?_
  dsimp only
  rw [smul_eq_mul,gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),mul_comm]
  rfl

end Wits.Gaussian.Stage

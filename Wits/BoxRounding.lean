/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxInteger

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 2200000
open Finset
set_option maxRecDepth 5000
def cLow : ℕ := 398942280401432
def cHigh : ℕ := 398942280401433
def lo (d : Bool) (x : ℕ) := cLow*bottom d x/scale
def hi (d : Bool) (x : ℕ) := cHigh*top d x/scale+1

theorem normal_box :
    (cLow:ℝ) ≤ prec*unitFactor ∧ (prec:ℝ)*unitFactor ≤ cHigh := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
  have hp : 0 < Real.sqrt (2*Real.pi) := by positivity
  rw [unitFactor,← div_eq_mul_inv]
  constructor
  · rw [le_div_iff₀ hp]
    norm_num only [prec,cLow]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,hs]
    linarith only [Real.pi_lt_d20]
  rw [div_le_iff₀ hp]
  norm_num only [prec,cHigh]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,hs]
  linarith only [Real.pi_gt_d20]

theorem rounded (d : Bool) (x : ℕ) :
    (lo d x:ℝ) ≤ (prec:ℝ)*(unitFactor*unnorm d (point x)) ∧
    (prec:ℝ)*(unitFactor*unnorm d (point x)) ≤ (hi d x:ℝ) := by
  have hn := unnorm_nn d (point_nn x)
  have hs : 0 < (scale:ℝ) := by exact_mod_cast scale_pos
  have hp : 0 ≤ (prec:ℝ)*unitFactor := mul_nonneg (by positivity) norm_pos.le
  obtain ⟨h1,h2⟩ := int_bounds d x
  constructor
  · have hl : (scale:ℝ)*(lo d x:ℝ) ≤ cLow*(bottom d x:ℝ) := by
      exact_mod_cast Nat.mul_div_le (cLow*bottom d x) scale
    apply le_of_mul_le_mul_left _ hs
    apply hl.trans
    exact (mul_le_mul normal_box.1 h1 (by positivity) hp).trans (le_of_eq (by ring))
  have hu : (cHigh:ℝ)*(top d x:ℝ) < (hi d x:ℝ)*scale := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul scale_pos).mp (Nat.lt_succ_self (cHigh*top d x/scale))
  apply le_of_mul_le_mul_right _ hs
  exact le_trans (le_of_eq (by ring : (prec:ℝ)*(unitFactor*unnorm d (point x))*scale =
    ((prec:ℝ)*unitFactor)*(scale*unnorm d (point x))))
    ((mul_le_mul normal_box.2 h2 (mul_nonneg hs.le hn) (by positivity)).trans hu.le)

def bell (x : ℝ) := gaussianPDFReal 0 1 x
theorem bell_eq (x : ℝ) : bell x = unitFactor*Quad.shape x := by
  rw [bell,normalize,W,zero_sub,neg_sq,neg_div,Quad.shape]
theorem bell_neg (x : ℝ) : bell (-x) = bell x := by
  rw [bell_eq,bell_eq,Quad.shape,Quad.shape,neg_sq]

def Q (x : ℝ) := noise.real (Ici x)

theorem Q_nn (x : ℝ) : 0 ≤ Q x := ENNReal.toReal_nonneg

theorem Q_neg (x : ℝ) : Q (-x) = 1-Q x := by
  have hn : noise.map (fun x => -x) = noise := Remote.reflect_map _
  have he : noise (Iic x) = noise (Iio x) := by
    letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
    exact measure_congr Iio_ae_eq_Iic.symm
  unfold Q
  conv_lhs => rw [← hn]
  rw [Measure.real,Measure.map_apply (by fun_prop) measurableSet_Ici,
    show (fun x : ℝ => -x) ⁻¹' Ici (-x) = Iic x by ext; simp,he,
    ← compl_Ici,← Measure.real_def,measureReal_compl measurableSet_Ici,probReal_univ]

theorem Q_zero : Q 0 = 1/2 := by
  have h := Q_neg 0
  rw [neg_zero] at h
  linarith

theorem Q_area {x : ℝ} (hx : 0 ≤ x) : Q x = 1/2-unitFactor*unnorm true x := by
  have he : noise.real (Ico 0 x) + noise.real (Ici x) = Q 0 := by
    rw [← measureReal_union (μ := noise) (s₁ := Ico 0 x) (s₂ := Ici x) (disjoint_left.mpr fun _ h h' => not_le.mpr h.2 h')
      measurableSet_Ici,Set.Ico_union_Ici_eq_Ici hx]
    rfl
  rw [Q_zero,Quad.mass_shape hx] at he
  exact eq_sub_of_add_eq' he

end Wits.Gaussian.TableBound

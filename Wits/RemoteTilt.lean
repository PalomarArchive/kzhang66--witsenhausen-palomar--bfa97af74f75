/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteSetup

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
/- Exponentially tilted majorants with any fraction strictly below the
   Gaussian exponent. This also treats the observation log upper bound. -/
def tilt (d w x : ℝ) := Real.exp (w*(d*x^2)/2)

theorem tilt_moments {v : ℝ≥0} (hv : v ≠ 0) {w : ℝ} (hw : w < 1) :
    Integrable (tilt (1/(v:ℝ)) w) (gaussianReal 0 v) ∧
    Integrable (fun x => x^2 * tilt (1/(v:ℝ)) w x) (gaussianReal 0 v) := by
  have hp : 0 < (v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  let c := (1-w)/(2*(v:ℝ))
  have hc : 0 < c := div_pos (sub_pos.mpr hw) (by positivity)
  have hsub (x : ℝ) :
      (gaussianPDF 0 v x).toReal * tilt (1/(v:ℝ)) w x =
      (Real.sqrt (2*Real.pi*v))⁻¹ * Real.exp (-c*x^2) := by
    rw [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..)]
    unfold gaussianPDFReal tilt c
    rw [sub_zero,mul_assoc,← Real.exp_add]
    congr 2
    field_simp
    ring
  have hq : Integrable (fun x : ℝ => x^2 * Real.exp (-c*x^2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hc
      (by norm_num : (-1:ℝ)<((2:ℕ):ℝ))
  simp only [gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  constructor
  · apply ((integrable_exp_neg_mul_sq hc).const_mul (Real.sqrt (2*Real.pi*v))⁻¹).congr
    exact .of_forall fun x => (hsub x).symm
  apply (hq.const_mul (Real.sqrt (2*Real.pi*v))⁻¹).congr
  filter_upwards with x
  simp only [smul_eq_mul]
  rw [mul_left_comm _ (x^2),mul_left_comm _ (x^2),hsub]
  
def size (x z : ℝ) := 1+x^2+z^2
def budget (p : Parameters) (w : ℝ) (a : ℝ × ℝ) :=
  size a.1 a.2 * Real.exp (w*(rate p*a.1^2+a.2^2)/2)

theorem budget_int (p : Parameters) {w : ℝ} (hw : w < 1) :
    Integrable (budget p w) (p.source.prod noise) := by
  obtain ⟨h1,h2⟩ := tilt_moments p.Vpos hw
  obtain ⟨h3,h4⟩ := tilt_moments (v := 1) one_ne_zero hw
  apply (((h1.add h2).mul_prod h3).add (h1.mul_prod h4)).congr
  filter_upwards with a
  simp only [Pi.add_apply,budget,rate,tilt,NNReal.coe_one,NNReal.coe_mk,size]
  rw [show w*(1/p.σ^2*a.1^2+a.2^2)/2 =
       w*(1/p.σ^2*a.1^2)/2 + w*(1/1*a.2^2)/2 by ring,Real.exp_add]
  ring!

theorem budget_nn (p : Parameters) (w : ℝ) (a : ℝ × ℝ) : 0 ≤ budget p w a := by
  unfold budget size
  positivity
end Wits.Gaussian.Remote

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CentralPairs
public import Wits.Certificates

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Central
open Parameters
set_option maxHeartbeats 2300000
variable {p : Parameters} {T : ℝ → ℝ}

def dens (p : Parameters) (x : ℝ) :=
  gaussianPDFReal 0 (⟨p.σ^2,sq_nonneg _⟩ : ℝ≥0) x

def bill (p : Parameters) (T : ℝ → ℝ) (x : ℝ) := dens p x * Remote.score p T (p.fit T) x

theorem nonnegative (p : Parameters) (T : ℝ → ℝ) (x : ℝ) : 0 ≤ Remote.score p T (p.fit T) x := by
  unfold Remote.score row
  exact add_nonneg (by positivity) (R_nn _ _)

theorem bill_cont (ht : T ∈ p.canonical) : Continuous (bill p T) := by
  have hd : Continuous (dens p) := by unfold dens gaussianPDFReal;fun_prop
  exact hd.mul (Remote.score_cont (Remote.canonical_policy ht))

theorem local_debit (ht : T ∈ p.canonical) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, bill p T x) ≤ p.optimum := by
  have hi : Integrable (Remote.score p T (p.fit T)) p.source := row_int ht.1 _
  have hh : (∫ x, Remote.score p T (p.fit T) x ∂p.source) = p.optimum :=
    (J_row ht.1 (p.k^2)).symm.trans ht.2.1
  rw [source,integral_gaussianReal_eq_integral_smul p.Vpos] at hh
  rw [source,gaussianReal_of_var_ne_zero _ p.Vpos,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul] at hi hh
  have hib : Integrable (bill p T) := hi
  rw [← hh,intervalIntegral.integral_of_le hab]
  exact setIntegral_le_integral hib (.of_forall fun x =>
    mul_nonneg (gaussianPDFReal_nonneg ..) (nonnegative p T x))

theorem density_floor (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) {x y : ℝ} (hx : y^2 ≤ x^2) :
    0.3989/5.002*Real.exp (-(x^2/(2*4.998^2))) ≤ dens p y := by
  have hp := p.hs
  simp only [dens,gaussianPDFReal,NNReal.coe_mk,sub_zero]
  erw [NNReal.coe_mk]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_sq hp.le]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · rw [← one_div,div_mul_eq_div_div]
    exact (div_le_div_of_nonneg_right Cert.normalizer.le (by norm_num : (0:ℝ) ≤ 5.002)).trans
      (div_le_div_of_nonneg_left (by positivity) hp hs')
  apply Real.exp_le_exp.mpr
  rw [← neg_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 4.998^2 ≤ p.σ^2 := pow_le_pow_left₀ (by norm_num) hs 2
  linarith only [mul_le_mul hx h1 (by norm_num) (sq_nonneg x)]

theorem cubic_floor {t : ℝ} (ht : 0 ≤ t) :
    1-t+t^2/2-t^3/6 ≤ Real.exp (-t) := by
  let f := fun x : ℝ => 1-x+x^2/2-Real.exp (-x)
  have h1 (x) : HasDerivAt f (-1+x+Real.exp (-x)) x := by
    unfold f
    convert (((hasDerivAt_id' x).const_sub 1).fun_add (((hasDerivAt_id' x).fun_pow 2).div_const 2)).fun_sub
      (hasDerivAt_id' x).fun_neg.exp using 1
    ring
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg fun x => (h1 x).differentiableAt
    intro x
    rw [(h1 x).deriv]
    linarith only [Real.add_one_le_exp (-x)]
  let g := fun x : ℝ => Real.exp (-x)-(1-x+x^2/2-x^3/6)
  have h2 (x) : HasDerivAt g (f x) x := by
    unfold f g
    convert (hasDerivAt_id' x).fun_neg.exp.fun_sub ((((hasDerivAt_id' x).const_sub 1).fun_add
      (((hasDerivAt_id' x).fun_pow 2).div_const 2)).fun_sub (((hasDerivAt_id' x).fun_pow 3).div_const 6)) using 1
    ring
  have hd : Differentiable ℝ g := fun x => (h2 x).differentiableAt
  have ha : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
    intro x hx
    rw [(h2 x).deriv]
    have he : f 0 = 0 := by norm_num [f]
    exact he.symm.le.trans (hm (show 0 ≤ x from interior_subset hx))
  have he : g 0 = 0 := by norm_num [g]
  exact sub_nonneg.mp (he.symm.le.trans (ha (le_refl (0:ℝ)) ht ht))

end Wits.Gaussian.Central

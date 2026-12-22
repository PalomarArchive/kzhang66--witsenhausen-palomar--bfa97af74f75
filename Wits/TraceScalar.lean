/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Suffix
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
/- S4.5. Retained likelihood and a scalar bound for every possible
   continuation. Use the quadratic lower bound on exp at positive inputs. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.Trace
open Packet
set_option maxHeartbeats 1100000

def barrier (F A : ℝ) := max (F-(max (1-A*F) 0)^2/(0.734*A)) 0
def trial (g p z₀ z : ℝ) := g*p/(p+Real.exp (g*(z-z₀)))
def lower (g p z₀ : ℝ) :=
  ∫ z in Icc (-5:ℝ) z₀, φ 0 z * (barrier (trial g p z₀ z) (-z))^2

theorem barrier_mono {F G A : ℝ} (ha : 0 < A) (hh : F ≤ G) :
    barrier F A ≤ barrier G A := by
  apply max_le_max _ le_rfl
  have h := max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left hh ha.le) 1) (le_refl (0:ℝ))
  exact sub_le_sub hh (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (le_max_right _ _) h 2) (by positivity))

theorem barrier_le {F A : ℝ} (hf : 0 ≤ F) (ha : 0 < A) : barrier F A ≤ F :=
  max_le (sub_le_self _ (by positivity)) hf

theorem barrier_trial {F A e : ℝ} (ha : 0 < A) (hf : 0 ≤ F) (he : 0 ≤ e)
    (hw : 0 < barrier F A) :
    (e+barrier F A)*Real.exp (-(A*e)-e^2/2) ≤ F := by
  have h1 : (e+barrier F A) ≤ F*(1+A*e+(A*e)^2/2) := by
    have hn : 0 ≤ (A*e)^2 := sq_nonneg _
    by_cases h : 1 ≤ A*F
    · linarith [barrier_le hf ha,mul_le_mul_of_nonneg_right h he,mul_nonneg hf hn]
    have hx : barrier F A = F-(1-A*F)^2/(0.734*A) := by
      unfold barrier at hw ⊢
      rw [max_eq_left (sub_nonneg.mpr (not_le.mp h).le)] at hw ⊢
      exact max_eq_left (lt_of_not_ge fun h0 => by rw [max_eq_right h0] at hw; exact lt_irrefl _ hw).le
    have hv : (F-barrier F A)*(0.734*A) = (1-A*F)^2 := by
      rw [hx,sub_sub_cancel,div_mul_cancel₀ _ (by positivity)]
    have hx' : 0.367 ≤ A*F := by
      by_contra! h'
      linarith [mul_pos hw ha,sq_nonneg (A*F-0.367)]
    apply le_of_mul_le_mul_left _ (show 0 < 0.734*A by positivity)
    linarith [sq_nonneg (1-A*F-0.367*(A*e)),mul_le_mul_of_nonneg_right hx' hn]
  have h2 := h1.trans (mul_le_mul_of_nonneg_left
    (Real.quadratic_le_exp_of_nonneg (mul_nonneg ha.le he)) hf)
  rw [show -(A*e)-e^2/2 = -(A*e+e^2/2) by ring,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (by positivity))) hf)

theorem trial_le {g p U prob z₀ z : ℝ}
    (hp : 0 ≤ p) (hprob : 0 ≤ prob) (hu : g*prob ≤ U)
    (hx : g*p ≤ U*Real.exp (g*(z-z₀))) :
    trial g p z₀ z ≤ U/(1+prob) := by
  rw [trial,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hu hp]

theorem negative_parameter (g : ℝ) (hg : 4.2 ≤ g) :
    0.49 ≤ lower g (-2) (-1) := by
  let f := fun z => φ 0 z*(barrier (trial g (-2) (-1) z) (-z))^2
  have h1 (z : ℝ) (hz : z ∈ Icc (-5:ℝ) (-1)) :
      -2+Real.exp (g*(z-(-1))) < 0 := by
    have he := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ g) (sub_nonpos.mpr hz.2))
    linarith
  have h2 : ContinuousOn f (Icc (-5) (-1)) := by
    have htr : ContinuousOn (trial g (-2) (-1)) (Icc (-5) (-1)) :=
      continuousOn_const.div (by fun_prop) (fun z hz => (h1 z hz).ne)
    have hr : ∀ z ∈ Icc (-5:ℝ) (-1), (0.734:ℝ)*(-z) ≠ 0 :=
      fun z hz => by linarith [hz.2]
    unfold f barrier φ gaussianPDFReal
    fun_prop (disch := exact hr)
  have hi : IntegrableOn f (Icc (-5) (-1)) volume := h2.integrableOn_Icc
  have hn (z : ℝ) : 0 ≤ f z := mul_nonneg (phi_pos _ _).le (sq_nonneg _)
  have hs : Icc (-2:ℝ) (-1) ⊆ Icc (-5:ℝ) (-1) :=
    Icc_subset_Icc (by norm_num) le_rfl
  have hu : 1 ≤ 4*unitFactor := by
    unfold unitFactor
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four,Real.sq_sqrt (by positivity : 0 < 2*Real.pi).le]
  have hd (z : ℝ) (hz : z ∈ Icc (-2:ℝ) (-1)) : 1/36 ≤ φ 0 z := by
    have he : Real.exp (z^2/2) ≤ 9 := by
      apply (Real.exp_le_exp.mpr (show z^2/2 ≤ 1+1 by
        nlinarith [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2)])).trans
      rw [Real.exp_add]
      have hb : Real.exp 1 ≤ 3 := by
        have hu := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
        have hv := pow_le_pow_left₀ (Real.exp_pos _).le hu 8
        rw [← Real.exp_nat_mul,show (↑(8:ℕ):ℝ)*(1/8) = 1 by norm_num] at hv
        exact hv.trans (by norm_num)
      nlinarith [Real.exp_pos 1]
    rw [φ,normalize,W,zero_sub,neg_sq,neg_div,Real.exp_neg,← div_eq_mul_inv,
      le_div_iff₀ (Real.exp_pos _)]
    linarith
  have he (z : ℝ) (hz : z ∈ Icc (-2:ℝ) (-1)) : 0.49 ≤ f z := by
    have hm : g ≤ trial g (-2) (-1) z := by
      rw [trial,le_div_iff_of_neg (h1 z (hs hz))]
      linarith [mul_pos (show 0 < g by linarith) (Real.exp_pos (g*(z-(-1))))]
    have hw : 1 ≤ -z*trial g (-2) (-1) z := by
      nlinarith [hz.2]
    have hb : 4.2 ≤ barrier (trial g (-2) (-1) z) (-z) := by
      rw [barrier,max_eq_right (sub_nonpos.mpr hw)]
      simpa using (hg.trans (hm.trans (le_max_left _ (0:ℝ))))
    have h := mul_le_mul (hd z hz) (pow_le_pow_left₀ (by norm_num) hb 2)
      (by positivity) (phi_pos _ _).le
    unfold f
    linarith
  have hc := setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hs) measurableSet_Icc he
  have he' := setIntegral_mono_set hi (.of_forall hn) (Filter.Eventually.of_forall hs)
  apply le_trans _ (hc.trans he')
  simp [setIntegral_const,Measure.real,Real.volume_Icc]
  norm_num
end Wits.Gaussian.Trace

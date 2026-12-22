/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ActionBounds

@[expose] public section
/- S17. Disintegration with an arbitrary finite base measure, including the
   restriction to the good event. Keep the normalization inside the ratio. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Transfer
open Reference
set_option maxHeartbeats 1200000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V D : Ω → ℝ} {F : Ω × ℝ → ℝ} {g : ℝ → ℝ}

def obs (U : Ω → ℝ) (p : Ω × ℝ) := U p.1 + p.2
def kern (U : Ω → ℝ) (y : ℝ) (x : Ω) := gaussianPDFReal (U x) 1 y
def wt (U : Ω → ℝ) (F : Ω × ℝ → ℝ) (p : Ω × ℝ) :=
  F (p.1,p.2-U p.1) * kern U p.2 p.1
def lift (μ : Measure Ω) (U : Ω → ℝ) (F : Ω × ℝ → ℝ) (y : ℝ) :=
  ∫ x, wt U F (x,y) ∂μ
def den (μ : Measure Ω) (U : Ω → ℝ) (y : ℝ) := ∫ x, kern U y x ∂μ
def cond (μ : Measure Ω) (U : Ω → ℝ) (F : Ω × ℝ → ℝ) (y : ℝ) :=
  lift μ U F y / den μ U y
def est (μ : Measure Ω) (U : Ω → ℝ) (F : Ω × ℝ → ℝ) (p : Ω × ℝ) :=
  cond μ U F (obs U p)
theorem mkern (h : Measurable U) (y : ℝ) : Measurable (kern U y) := by
  unfold kern gaussianPDFReal
  fun_prop
omit [MeasurableSpace Ω] in
theorem kp (U : Ω → ℝ) (y : ℝ) (x : Ω) : 0 < kern U y x := by
  rw [kern,normalize]
  exact mul_pos norm_pos (Wpos _ _)
theorem ki (μ : Measure Ω) [IsFiniteMeasure μ] (h : Measurable U) (y : ℝ) :
    Integrable (kern U y) μ := by
  apply (integrable_const unitFactor).mono' (mkern h y).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (kp _ _ _),kern,normalize]
  exact mul_le_of_le_one_right norm_pos.le (Wle _ _)
theorem dp (hμ : μ ≠ 0) (h : Measurable U) (y : ℝ) : 0 < den μ U y := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (kp U y x).le) (ki μ h y)).mpr
  rw [show Function.support (kern U y) = univ by ext x; simp [Function.mem_support,(kp U y x).ne']]
  exact (Measure.measure_univ_pos.mpr hμ)
theorem mwt (h : Measurable U) (hf : Measurable F) : Measurable (wt U F) := by
  unfold wt kern gaussianPDFReal
  fun_prop
theorem mlift (μ : Measure Ω) [IsFiniteMeasure μ] (h : Measurable U) (hf : Measurable F) :
    Measurable (lift μ U F) :=
  (mwt h hf).stronglyMeasurable.integral_prod_left'.measurable
theorem mden (μ : Measure Ω) [IsFiniteMeasure μ] (h : Measurable U) : Measurable (den μ U) :=
  (show Measurable (fun p : Ω × ℝ => kern U p.2 p.1) by
    unfold kern gaussianPDFReal; fun_prop).stronglyMeasurable.integral_prod_left'.measurable
theorem mcond (μ : Measure Ω) [IsFiniteMeasure μ] (h : Measurable U) (hf : Measurable F) :
    Measurable (cond μ U F) := (mlift μ h hf).div (mden μ h)
theorem mest (μ : Measure Ω) [IsFiniteMeasure μ] (h : Measurable U) (hf : Measurable F) :
    Measurable (est μ U F) := (mcond μ h hf).comp ((h.comp measurable_fst).add measurable_snd)

theorem shift (u : ℝ) (hg : Measurable g) :
    (∫ z, g (u+z) ∂noise) = ∫ y, g y * gaussianPDFReal u 1 y := by
  have e := integral_map (φ := fun z : ℝ => u+z) (μ := noise) (measurable_const.add measurable_id :
    Measurable (fun z : ℝ => u+z)).aemeasurable hg.aestronglyMeasurable
  unfold noise at e
  rw [gaussianReal_map_const_add,zero_add,integral_gaussianReal_eq_integral_smul one_ne_zero] at e
  exact e.symm.trans (integral_congr_ae (.of_forall fun y => by dsimp only; rw [smul_eq_mul,mul_comm]))

theorem shift_iff (u : ℝ) (hg : Measurable g) :
    Integrable (fun z => g (u+z)) noise ↔ Integrable (fun y => g y * gaussianPDFReal u 1 y) := by
  have he := integrable_map_measure (f := fun z : ℝ => u+z) (μ := noise) hg.aestronglyMeasurable
    (measurable_const.add measurable_id : Measurable (fun z : ℝ => u+z)).aemeasurable
  unfold noise at he ⊢
  rw [gaussianReal_map_const_add,zero_add,gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun x => ENNReal.ofReal_lt_top)] at he
  simp only [Function.comp_def,smul_eq_mul,gaussianPDF,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),mul_comm] at he
  exact he.symm

omit [IsFiniteMeasure μ] in
theorem wt_iff (h : Measurable U) (hf : Measurable F) :
    Integrable F (μ.prod noise) ↔ Integrable (wt U F) (μ.prod volume) := by
  rw [integrable_prod_iff hf.aestronglyMeasurable,
    integrable_prod_iff (mwt h hf).aestronglyMeasurable]
  have hm (x : Ω) : Measurable (fun y : ℝ => F (x,y-U x)) := by fun_prop
  have he (x : Ω) : (∫ z, ‖F (x,z)‖ ∂noise) = ∫ y, ‖wt U F (x,y)‖ := by
    simpa only [add_sub_cancel_left,wt,kern,norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)] using shift (U x) (hm x).norm
  simp_rw [he]
  refine and_congr ?_ Iff.rfl
  apply eventually_congr
  filter_upwards with x
  simpa only [add_sub_cancel_left,wt,kern] using shift_iff (U x) (hm x)

theorem lift_eq (h : Measurable U) (hf : Measurable F) (hi : Integrable F (μ.prod noise)) :
    (∫ p, F p ∂μ.prod noise) = ∫ y, lift μ U F y := by
  unfold lift
  rw [integral_prod _ hi,← integral_prod_symm (wt U F) ((wt_iff h hf).mp hi),
    integral_prod _ ((wt_iff h hf).mp hi)]
  apply integral_congr_ae
  filter_upwards with x
  simpa only [add_sub_cancel_left,wt,kern] using shift (U x)
    (show Measurable (fun y : ℝ => F (x,y-U x)) by fun_prop)


theorem obs_iff (h : Measurable U) (hg : Measurable g) (hn : ∀ y, 0 ≤ g y) :
    Integrable (fun p => g (obs U p)) (μ.prod noise) ↔
      Integrable (fun y => g y * den μ U y) := by
  have hm : Measurable (fun p => g (obs U p)) := hg.comp ((h.comp measurable_fst).add (measurable_snd (β := ℝ)))
  rw [wt_iff h (show Measurable (fun p => g (obs U p)) from hm),
    integrable_prod_iff' (mwt h hm).aestronglyMeasurable]
  change ((∀ᵐ y : ℝ, Integrable (fun x => wt U (fun p => g (obs U p)) (x,y)) μ) ∧
    Integrable (fun y => ∫ x, ‖wt U (fun p => g (obs U p)) (x,y)‖ ∂μ)) ↔ _
  simp only [wt,obs,add_sub_cancel]
  have e (x : Ω) (y : ℝ) : ‖g y * kern U y x‖ = g y * kern U y x := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn y) (kp U y x).le)]
  simp_rw [e,integral_const_mul]
  exact and_iff_right (.of_forall fun y => (ki μ h y).const_mul (g y))

theorem obs_eq (h : Measurable U) (hg : Measurable g)
    (hi : Integrable (fun p => g (obs U p)) (μ.prod noise)) :
    (∫ p, g (obs U p) ∂μ.prod noise) = ∫ y, g y * den μ U y := by
  rw [lift_eq h (by unfold obs; fun_prop) hi]
  simp only [lift,wt,obs,add_sub_cancel,integral_const_mul,den]

theorem transfer {A : ℝ → ℝ} (h : Measurable U) (hg : Measurable g) (hn : ∀ y, 0 ≤ g y)
    (hi : Integrable A) (hb : ∀ᵐ y, g y * den μ U y ≤ A y) :
    Integrable (fun p => g (obs U p)) (μ.prod noise) ∧
      (∫ p, g (obs U p) ∂μ.prod noise) ≤ ∫ y, A y := by
  have hd : Integrable (fun y => g y * den μ U y) := by
    apply hi.mono' (hg.mul (mden μ h)).aestronglyMeasurable
    filter_upwards [hb] with y hy
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn y)
      (show 0 ≤ den μ U y from integral_nonneg fun x => (kp U y x).le))]
    exact hy
  have hp := (obs_iff h hg hn).mpr hd
  exact ⟨hp,by rw [obs_eq h hg hp]; exact integral_mono_ae hd hi hb⟩

theorem jensen (hμ : μ ≠ 0) (h : Measurable U) (F : Ω × ℝ → ℝ) (y : ℝ)
    (h₁ : Integrable (fun x => wt U F (x,y)) μ)
    (h₂ : Integrable (fun x => wt U (fun p => F p ^2) (x,y)) μ) :
    (cond μ U F y)^2 * den μ U y ≤ lift μ U (fun p => F p ^2) y := by
  let a := cond μ U F y
  have he : a * den μ U y = lift μ U F y := div_mul_cancel₀ _ (dp hμ h y).ne'
  have hl := integral_mono ((h₁.const_mul (2*a)).sub ((ki μ h y).const_mul (a^2))) h₂
    (fun x => by
      simp only [Pi.sub_apply,wt]
      linarith only [mul_nonneg (sq_nonneg (F (x,y-U x)-a)) (kp U y x).le])
  simp only [Pi.sub_apply] at hl
  rw [integral_sub (h₁.const_mul _) ((ki μ h y).const_mul _),integral_const_mul,integral_const_mul] at hl
  change 2*a*lift μ U F y - a^2*den μ U y ≤ lift μ U (fun p => F p ^2) y at hl
  rw [← he] at hl
  change a^2 * den μ U y ≤ _
  linarith only [hl]

theorem contract (hμ : μ ≠ 0) (h : Measurable U) (hf : Measurable F)
    (h₁ : Integrable F (μ.prod noise)) (h₂ : Integrable (fun p => F p^2) (μ.prod noise)) :
    Integrable (fun p => est μ U F p ^ 2) (μ.prod noise) ∧
      (∫ p, est μ U F p ^ 2 ∂μ.prod noise) ≤ ∫ p, F p ^2 ∂μ.prod noise := by
  have i₁ := (wt_iff h hf).mp h₁
  have i₂ := (wt_iff h (hf.pow_const 2)).mp h₂
  rw [lift_eq h (hf.pow_const 2) h₂]
  apply transfer (g := fun y => cond μ U F y ^2) h ((mcond μ h hf).pow_const 2)
    (fun _ => sq_nonneg _) i₂.integral_prod_right
  filter_upwards [i₁.prod_left_ae,i₂.prod_left_ae] with y hy hz
  exact jensen hμ h F y hy hz

theorem contract_four (hμ : μ ≠ 0) (h : Measurable U) (hf : Measurable F)
    (h₁ : Integrable F (μ.prod noise)) (h₂ : Integrable (fun p => F p^2) (μ.prod noise))
    (h₄ : Integrable (fun p => F p^4) (μ.prod noise)) :
    Integrable (fun p => est μ U F p ^ 4) (μ.prod noise) ∧
      (∫ p, est μ U F p ^ 4 ∂μ.prod noise) ≤ ∫ p, F p ^4 ∂μ.prod noise := by
  have i₁ := (wt_iff h hf).mp h₁
  have i₂ := (wt_iff h (hf.pow_const 2)).mp h₂
  have i₄ := (wt_iff h (hf.pow_const 4)).mp h₄
  rw [lift_eq h (hf.pow_const 4) h₄]
  apply transfer (g := fun y => cond μ U F y ^4) h ((mcond μ h hf).pow_const 4)
    (fun _ => by positivity) i₄.integral_prod_right
  filter_upwards [i₁.prod_left_ae,i₂.prod_left_ae,i₄.prod_left_ae] with y hy hz ha
  have hsq : cond μ U F y ^2 ≤ cond μ U (fun p => F p ^2) y :=
    (le_div_iff₀ (dp hμ h y)).mpr (jensen hμ h F y hy hz)
  have eq : (fun p => (F p^2)^2) = fun p => F p^4 := by ext;ring
  have hm := jensen hμ h (fun p => F p^2) y hz (by rw [eq];exact ha)
  rw [eq] at hm
  have hn := pow_le_pow_left₀ (sq_nonneg _) hsq 2
  rw [← pow_mul] at hn
  exact (mul_le_mul_of_nonneg_right hn (dp hμ h y).le).trans hm
end Wits.Gaussian.Transfer

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GoodSet

@[expose] public section
/- A bound valid even when the complementary measure is zero. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Transfer
open Reference
set_option maxHeartbeats 1200000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V D : Ω → ℝ} {F : Ω × ℝ → ℝ} {g : ℝ → ℝ}

variable {R : ℝ} {G : Set Ω}
def clipZ (R : ℝ) (p : Ω × ℝ) := max (-R) (min R p.2)
def excess (R z : ℝ) := max (|z|-R) 0
theorem clip_meas (R : ℝ) : Measurable (clipZ (Ω := Ω) R) := by unfold clipZ; fun_prop
omit [MeasurableSpace Ω] in
theorem clip_max (hr : 0 ≤ R) (p : Ω × ℝ) : |clipZ R p| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
omit [MeasurableSpace Ω] in
theorem clip_err (hr : 0 ≤ R) (p : Ω × ℝ) : |p.2-clipZ R p| = excess R p.2 := by
  unfold clipZ excess
  rcases le_total p.2 (-R) with h|h
  · rw [min_eq_right (by linarith),max_eq_left h,abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith),max_eq_left (by linarith)]
    ring
  rcases le_total p.2 R with k|k
  · rw [min_eq_right k,max_eq_right h,sub_self,abs_zero,
      max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨h,k⟩))]
  · rw [min_eq_left k,max_eq_right (by linarith),abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith),max_eq_left (by linarith)]

theorem clip_int (μ : Measure Ω) [IsFiniteMeasure μ] (hu : Measurable U)
    (hr : 0 ≤ R) (y : ℝ) :
    Integrable (fun x => wt U (clipZ R) (x,y)) μ ∧
      |lift μ U (clipZ R) y| ≤ R * den μ U y := by
  have hi := (ki μ hu y).const_mul R
  have hl (x : Ω) : ‖wt U (clipZ R) (x,y)‖ ≤ R * kern U y x := by
    rw [Real.norm_eq_abs,wt,abs_mul,abs_of_pos (kp _ _ _)]
    exact mul_le_mul_of_nonneg_right (clip_max hr _) (kp _ _ _).le
  have hj : Integrable (fun x => wt U (clipZ R) (x,y)) μ :=
    hi.mono' ((mwt hu (clip_meas _)).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable (.of_forall hl)
  refine ⟨hj,?_⟩
  unfold lift den
  rw [← Real.norm_eq_abs,← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hj.norm hi hl)
theorem clip_cond (hμ : μ ≠ 0) (hu : Measurable U) (hr : 0 ≤ R) (y : ℝ) :
    |cond μ U (clipZ R) y| ≤ R := by
  rw [cond,abs_div,abs_of_pos (dp hμ hu y)]
  exact (div_le_iff₀ (dp hμ hu y)).mpr (clip_int μ hu hr y).2
theorem mix_scalar {p q a b c : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (ha : |a| ≤ R) (hb : |b| ≤ R*q) (hc : c*(p+q)=a*p+b) :
    (c-a)^2 * p ≤ R^2*q := by
  have e : |(c-a)*(p+q)| ≤ 2*R*q := by
    rw [show (c-a)*(p+q)=b-a*q by linarith]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hq]
    linarith [mul_le_mul_of_nonneg_right ha hq]
  have k := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at k
  apply le_of_mul_le_mul_right _ (show 0 < (p+q)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right k hp.le, mul_nonneg
    (show 0 ≤ R^2*q by positivity) (sq_nonneg (p-q))]

theorem mix_density (hμ : μ ≠ 0) (hg : MeasurableSet G) (hp : μ.restrict G ≠ 0)
    (hu : Measurable U) (hr : 0 ≤ R) (y : ℝ) :
    (cond μ U (clipZ R) y - cond (μ.restrict G) U (clipZ R) y)^2 *
      den (μ.restrict G) U y ≤ R^2 * den (μ.restrict Gᶜ) U y := by
  apply mix_scalar (dp hp hu y) (show 0 ≤ den (μ.restrict Gᶜ) U y from integral_nonneg (fun x => (kp U y x).le))
    (clip_cond hp hu hr y) (clip_int (μ.restrict Gᶜ) hu hr y).2
  rw [show den (μ.restrict G) U y + den (μ.restrict Gᶜ) U y = den μ U y from
    integral_add_compl hg (ki μ hu y),cond,cond,div_mul_cancel₀ _ (dp hμ hu y).ne',
    div_mul_cancel₀ _ (dp hp hu y).ne']
  exact (integral_add_compl hg (clip_int μ hu hr y).1).symm

theorem den_mass (μ : Measure Ω) [IsFiniteMeasure μ] (hu : Measurable U) :
    Integrable (den μ U) ∧ (∫ y, den μ U y) = μ.real univ := by
  have hm : Measurable (fun _ : ℝ => (1:ℝ)) := measurable_const
  have hi := (obs_iff (μ := μ) hu hm (fun _ => zero_le_one)).mp (integrable_const _)
  have he := obs_eq (μ := μ) hu hm (integrable_const _)
  simp only [one_mul] at hi he
  simp only [integral_const,smul_eq_mul,mul_one,Measure.real,← univ_prod_univ,
      Measure.prod_prod,measure_univ] at he
  exact ⟨hi,he.symm⟩

def keep (G : Set Ω) (f : Ω × ℝ → ℝ) := (G ×ˢ (univ : Set ℝ)).indicator f

theorem clip_mixture (hμ : μ ≠ 0) (hg : MeasurableSet G) (hp : μ.restrict G ≠ 0)
    (hu : Measurable U) (hr : 0 ≤ R) :
    Bound (μ.prod noise) (fun p => est μ U (clipZ R) p -
      keep G (est (μ.restrict G) U (clipZ R)) p) (Real.sqrt 2*R*Real.sqrt (μ.real Gᶜ)) := by
  let f := est μ U (clipZ R)
  let g := est (μ.restrict G) U (clipZ R)
  let k := fun p => f p - keep G g p
  have mm : Measurable k := (mest μ hu (clip_meas R)).sub
    ((mest (μ.restrict G) hu (clip_meas R)).indicator (hg.prod MeasurableSet.univ))
  have i : Integrable (fun p => k p^2) (μ.prod noise) := by
    apply (integrable_const ((2*R)^2)).mono' (mm.pow_const 2).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    apply (abs_sub _ _).trans
    have l : |f p| ≤ R := clip_cond hμ hu hr _
    have m : |keep G g p| ≤ R := by
      unfold keep
      by_cases e : p ∈ G ×ˢ (univ : Set ℝ)
      · rw [indicator_of_mem e];exact clip_cond hp hu hr _
      · rw [indicator_of_notMem e,abs_zero];exact hr
    linarith
  have h0 := den_mass (μ.restrict Gᶜ) hu
  have h1 := (transfer (μ := μ.restrict G) (g := fun y =>
    (cond μ U (clipZ R) y - cond (μ.restrict G) U (clipZ R) y)^2)
    hu (((mcond μ hu (clip_meas R)).sub (mcond (μ.restrict G) hu (clip_meas R))).pow_const 2)
    (fun _ => sq_nonneg _) (h0.1.const_mul (R^2)) (.of_forall (mix_density hμ hg hp hu hr))).2
  rw [integral_const_mul,h0.2,Measure.real,Measure.restrict_apply_univ] at h1
  have h2 : (∫ p, k p ^2 ∂(μ.restrict G).prod noise) ≤ R^2*μ.real Gᶜ := by
    refine le_trans (le_of_eq ?_) h1
    apply integral_congr_ae
    rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (hg.prod MeasurableSet.univ)] with p ht
    unfold k keep
    rw [indicator_of_mem ht]
    rfl
  have h3 : (∫ p, k p ^2 ∂(μ.restrict Gᶜ).prod noise) ≤ R^2*μ.real Gᶜ := by
    rw [Measure.restrict_prod_eq_prod_univ]
    apply (integral_mono_ae i.restrict (integrable_const (R^2)) ?_).trans
    · simp [Measure.real,Measure.prod_prod,mul_comm]
    filter_upwards [ae_restrict_mem (hg.compl.prod MeasurableSet.univ)] with p ht
    have hn : p ∉ G ×ˢ (univ : Set ℝ) := fun e => ht.1 e.1
    unfold k keep
    rw [indicator_of_notMem hn,sub_zero,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (clip_cond hμ hu hr _) _
  refine ⟨mm,i,?_⟩
  change (∫ p, k p^2 ∂μ.prod noise) ≤ _
  rw [← integral_add_compl (hg.prod MeasurableSet.univ) i,← Measure.restrict_prod_eq_prod_univ,
    show (G ×ˢ (univ : Set ℝ))ᶜ = Gᶜ ×ˢ univ by ext; simp,← Measure.restrict_prod_eq_prod_univ,
    mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sq_sqrt measureReal_nonneg]
  linarith
end Wits.Gaussian.Transfer

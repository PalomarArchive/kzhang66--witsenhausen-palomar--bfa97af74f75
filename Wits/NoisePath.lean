/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Moments

@[expose] public section
/- Differentiate the conditional score at the moving observation. Only a bound
   on the displacement almost everywhere under the restricted measure is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Transfer
open Reference
set_option maxHeartbeats 1200000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V D : Ω → ℝ} {F : Ω × ℝ → ℝ} {g : ℝ → ℝ}

def lin (U D : Ω → ℝ) (t : ℝ) (x : Ω) := U x + t*D x
def noz (p : Ω × ℝ) := p.2
def noz2 (p : Ω × ℝ) := p.2^2
def dz (D : Ω → ℝ) (p : Ω × ℝ) := D p.1*p.2
def dc (D : Ω → ℝ) (p : Ω × ℝ) := D p.1*(p.2^2-1)
def va (μ : Measure Ω) (U : Ω → ℝ) (y : ℝ) :=
  cond μ U noz2 y - cond μ U noz y ^ 2
def vel (μ : Measure Ω) (U D : Ω → ℝ) (p : Ω × ℝ) :=
  (1-va μ U (obs U p))*D p.1 + est μ U (dc D) p - est μ U noz p * est μ U (dz D) p

theorem mlin (hu : Measurable U) (hd : Measurable D) (t : ℝ) :
    Measurable (lin U D t) := by unfold lin;fun_prop
omit [MeasurableSpace Ω] in
theorem kernel0 (U : Ω → ℝ) (y : ℝ) (x : Ω) : kern U y x ≤ unitFactor := by
  rw [kern,normalize]; exact mul_le_of_le_one_right norm_pos.le (Wle _ _)
omit [MeasurableSpace Ω] in
theorem kernel1 (U : Ω → ℝ) (y : ℝ) (x : Ω) : |wt U noz (x,y)| ≤ unitFactor := by
  simp only [wt,noz,abs_mul,abs_of_pos norm_pos,abs_of_pos (Wpos y (U x)),kern,normalize,abs_sub_comm y (U x)]
  have h := mul_le_mul_of_nonneg_left (weighted_abs y (U x)) norm_pos.le
  linarith
omit [MeasurableSpace Ω] in
theorem kernel2 (U : Ω → ℝ) (y : ℝ) (x : Ω) : |wt U noz2 (x,y)| ≤ 2*unitFactor := by
  simp only [wt,noz2,abs_mul,abs_of_pos norm_pos,abs_of_pos (Wpos y (U x)),abs_of_nonneg (sq_nonneg (y-U x)),kern,normalize]
  linarith [mul_le_mul_of_nonneg_left (weighted_sq y (U x)) norm_pos.le]
theorem iz (μ : Measure Ω) [IsFiniteMeasure μ] (hu : Measurable U) (y : ℝ) :
    Integrable (fun x => wt U noz (x,y)) μ := by
  apply (integrable_const unitFactor).mono'
    (((mwt hu (show Measurable noz by exact measurable_snd)).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  filter_upwards with x
  exact (Real.norm_eq_abs _).le.trans (kernel1 _ _ _)
theorem iz2 (μ : Measure Ω) [IsFiniteMeasure μ] (hu : Measurable U) (y : ℝ) :
    Integrable (fun x => wt U noz2 (x,y)) μ := by
  apply (integrable_const (2*unitFactor)).mono'
    (((mwt hu (show Measurable noz2 by exact measurable_snd.pow_const 2)).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  filter_upwards with x
  exact (Real.norm_eq_abs _).le.trans (kernel2 _ _ _)
theorem va_range (hμ : μ ≠ 0) (hu : Measurable U) (y : ℝ) :
    0 ≤ va μ U y ∧ va μ U y ≤ cond μ U noz2 y := by
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ (dp hμ hu y)).mpr
    (jensen hμ hu noz y (iz μ hu y) (iz2 μ hu y))),sub_le_self _ (sq_nonneg _)⟩

omit [MeasurableSpace Ω] in
theorem kernel_diff (U D : Ω → ℝ) (p : Ω × ℝ) (x : Ω) (t : ℝ) :
    HasDerivAt (fun s => kern (lin U D s) (obs (lin U D s) p) x)
      ((D x-D p.1)*wt (lin U D t) noz (x,obs (lin U D t) p)) t ∧
    HasDerivAt (fun s => wt (lin U D s) noz (x,obs (lin U D s) p))
      ((D p.1-D x)*(kern (lin U D t) (obs (lin U D t) p) x -
        wt (lin U D t) noz2 (x,obs (lin U D t) p))) t := by
  have hz : HasDerivAt (fun s => obs (lin U D s) p - lin U D s x) (D p.1-D x) t := by
    simpa [obs,lin] using! ((((hasDerivAt_const t (U p.1)).add
      ((hasDerivAt_id' t).mul_const (D p.1))).add_const p.2).sub
        ((hasDerivAt_const t (U x)).add ((hasDerivAt_id' t).mul_const (D x))))
  have e (s) : kern (lin U D s) (obs (lin U D s) p) x =
      unitFactor * Real.exp (- (obs (lin U D s) p - lin U D s x)^2 / 2) := by
    rw [kern,normalize,W,sub_sq_comm]
  have h0 : HasDerivAt (fun s => kern (lin U D s) (obs (lin U D s) p) x)
      ((D x-D p.1)*wt (lin U D t) noz (x,obs (lin U D t) p)) t := by
    simp only [wt,noz,e]
    convert! (((hz.pow 2).neg.div_const 2).exp.const_mul unitFactor) using 1
    norm_num
    ring
  refine ⟨h0,?_⟩
  convert! hz.mul h0 using 1
  simp only [wt,noz,noz2]
  ring

variable {B : ℝ}
theorem den_diff (hu : Measurable U) (hd : Measurable D) (hb : ∀ᵐ x ∂μ, |D x| ≤ B)
    (p : Ω × ℝ) (t : ℝ) :
    HasDerivAt (fun s => den μ (lin U D s) (obs (lin U D s) p))
      (lift μ (lin U D t) (dz D) (obs (lin U D t) p) -
        D p.1 * lift μ (lin U D t) noz (obs (lin U D t) p)) t := by
  let L := lin U D
  let Y := fun s => obs (L s) p
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s x => kern (L s) (Y s) x)
    (F' := fun s x => (D x-D p.1)*wt (L s) noz (x,Y s))
    (bound := fun _ => (B+|D p.1|)*unitFactor) (x₀ := t)
    (Metric.ball_mem_nhds t (by norm_num : (0:ℝ)<1))
    (.of_forall fun s => (ki μ (mlin hu hd s) _).aestronglyMeasurable)
    (ki μ (mlin hu hd t) _)
    ((hd.aestronglyMeasurable.sub aestronglyMeasurable_const).mul (iz μ (mlin hu hd t) (Y t)).aestronglyMeasurable)
    (by
      filter_upwards [hb] with x hx s _
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add hx le_rfl)) (kernel1 _ _ _)
        (abs_nonneg _) (by linarith [abs_nonneg (D x),abs_nonneg (D p.1)]))
    (integrable_const _) (.of_forall fun x s _ => (kernel_diff U D p x s).1)
  have hi := (iz μ (mlin hu hd t) (Y t)).const_mul (D p.1)
  have he : (fun x => (D x-D p.1)*wt (L t) noz (x,Y t)) =
      fun x => wt (L t) (dz D) (x,Y t) - D p.1*wt (L t) noz (x,Y t) := by
    ext x; simp only [wt,noz,dz]; ring
  rw [he] at h
  have i : Integrable (fun x => wt (L t) (dz D) (x,Y t)) μ :=
    by apply (h.1.add hi).congr; filter_upwards with x; simp only [Pi.add_apply,L,wt,noz,dz]; ring
  have e := h.2
  rw [integral_sub i hi,integral_const_mul] at e
  exact e

theorem num_diff (hu : Measurable U) (hd : Measurable D) (hb : ∀ᵐ x ∂μ, |D x| ≤ B)
    (p : Ω × ℝ) (t : ℝ) :
    HasDerivAt (fun s => lift μ (lin U D s) noz (obs (lin U D s) p))
      (D p.1 * (den μ (lin U D t) (obs (lin U D t) p) -
       lift μ (lin U D t) noz2 (obs (lin U D t) p)) +
       lift μ (lin U D t) (dc D) (obs (lin U D t) p)) t := by
  let L := lin U D
  let Y := fun s => obs (L s) p
  let A := fun s x => kern (L s) (Y s) x - wt (L s) noz2 (x,Y s)
  have ia : Integrable (A t) μ := (ki μ (mlin hu hd t) (Y t)).sub (iz2 μ (mlin hu hd t) (Y t))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s x => wt (L s) noz (x,Y s))
    (F' := fun s x => (D p.1-D x)*A s x)
    (bound := fun _ => (|D p.1|+B)*(3*unitFactor)) (x₀ := t)
    (Metric.ball_mem_nhds t (by norm_num : (0:ℝ)<1))
    (.of_forall fun s => (iz μ (mlin hu hd s) _).aestronglyMeasurable)
    (iz μ (mlin hu hd t) _)
    ((aestronglyMeasurable_const.sub hd.aestronglyMeasurable).mul ia.aestronglyMeasurable)
    (by
      filter_upwards [hb] with x hx s _
      rw [Real.norm_eq_abs,abs_mul]
      refine mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl hx)) ?_
        (abs_nonneg _) (by linarith [abs_nonneg (D x),abs_nonneg (D p.1)])
      apply (abs_sub _ _).trans
      rw [abs_of_pos (kp _ _ _)]
      linarith [kernel0 (L s) (Y s) x,kernel2 (L s) (Y s) x])
    (integrable_const _) (.of_forall fun x s _ => (kernel_diff U D p x s).2)
  have he : (fun x => (D p.1-D x)*A t x) =
      fun x => D p.1*A t x + wt (L t) (dc D) (x,Y t) := by
    ext x; simp only [A,wt,noz2,dc]; ring
  have i : Integrable (fun x => wt (L t) (dc D) (x,Y t)) μ := by
    apply (h.1.sub (ia.const_mul (D p.1))).congr
    filter_upwards with x
    simp only [Pi.sub_apply,A,wt,noz2,dc]
    ring
  have e := h.2
  rw [he,integral_add (ia.const_mul _) i,integral_const_mul] at e
  unfold A L at e
  rw [integral_sub (ki μ (mlin hu hd t) _) (iz2 μ (mlin hu hd t) _)] at e
  exact e

theorem path_diff (hμ : μ ≠ 0) (hu : Measurable U) (hd : Measurable D) (hb : ∀ᵐ x ∂μ, |D x| ≤ B)
    (p : Ω × ℝ) (t : ℝ) :
    HasDerivAt (fun s => est μ (lin U D s) noz p) (vel μ (lin U D t) D p) t := by
  have hp := (dp hμ (mlin hu hd t) (obs (lin U D t) p)).ne'
  have e := (num_diff hu hd hb p t).div (den_diff hu hd hb p t) hp
  convert! e using 1
  simp only [vel,va,est,cond]
  field_simp
  ring

theorem mpath (μ : Measure Ω) [IsFiniteMeasure μ] (hu : Measurable U) (hd : Measurable D)
    (hf : Measurable F) : Measurable (fun w : ℝ × Ω × ℝ => est μ (lin U D w.1) F w.2) := by
  have he : Measurable (fun q : (ℝ × Ω × ℝ) × Ω =>
      wt (lin U D q.1.1) F (q.2,obs (lin U D q.1.1) q.1.2)) := by
    unfold wt kern gaussianPDFReal obs lin
    fun_prop
  have he' : Measurable (fun q : (ℝ × Ω × ℝ) × Ω =>
      kern (lin U D q.1.1) (obs (lin U D q.1.1) q.1.2) q.2) := by
    unfold kern gaussianPDFReal obs lin
    fun_prop
  exact he.stronglyMeasurable.integral_prod_right'.measurable.div
    he'.stronglyMeasurable.integral_prod_right'.measurable
theorem mvel (μ : Measure Ω) [IsFiniteMeasure μ] (hu : Measurable U) (hd : Measurable D) :
    Measurable (fun w : ℝ × Ω × ℝ => vel μ (lin U D w.1) D w.2) := by
  have h₁ := mpath μ hu hd (show Measurable noz from measurable_snd)
  have h₂ := mpath μ hu hd (show Measurable noz2 from measurable_snd.pow_const 2)
  have h₃ := mpath μ hu hd (show Measurable (dc D) by unfold dc;fun_prop)
  have h₄ := mpath μ hu hd (show Measurable (dz D) by unfold dz;fun_prop)
  exact (((measurable_const.sub (h₂.sub (h₁.pow_const 2))).mul
    (hd.comp (measurable_fst.comp measurable_snd))).add h₃).sub (h₁.mul h₄)
end Wits.Gaussian.Transfer

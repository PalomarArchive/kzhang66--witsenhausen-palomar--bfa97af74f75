/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RmsCalc

@[expose] public section
/- Conditional Jensen and independence, retaining the restricted mass. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Transfer
open Reference
set_option maxHeartbeats 1200000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V D : Ω → ℝ} {F : Ω × ℝ → ℝ} {g : ℝ → ℝ}

variable {a B : ℝ}
theorem variance_four (hμ : μ ≠ 0) (hm : μ.real univ ≤ 1) (hu : Measurable U) :
    Integrable (fun p => (1-va μ U (obs U p))^4) (μ.prod noise) ∧
    (∫ p, (1-va μ U (obs U p))^4 ∂μ.prod noise) ≤ 106 := by
  have mn : Measurable (noz2 (Ω := Ω)) := measurable_snd.pow_const 2
  have he := contract_four hμ hu mn (snd_moment μ 2).1
    (by simp only [noz2,← pow_mul];exact (snd_moment μ 4).1)
    (by simp only [noz2,← pow_mul];exact (snd_moment μ 8).1)
  have hp : ∀ p : Ω × ℝ, (1-va μ U (obs U p))^4 ≤ 1 + est μ U noz2 p ^4 := by
    intro p
    obtain ⟨hv,hw⟩ := va_range hμ hu (obs U p)
    change va μ U (obs U p) ≤ est μ U noz2 p at hw
    rcases le_total (va μ U (obs U p)) 1 with h|h
    · have hl := pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self (1:ℝ) hv) 4
      linarith [show 0 ≤ est μ U noz2 p^4 by positivity]
    · rw [show 1-va μ U (obs U p) = -(va μ U (obs U p)-1) by ring,Even.neg_pow (by decide : Even 4)]
      linarith [pow_le_pow_left₀ (sub_nonneg.mpr h) (show va μ U (obs U p)-1 ≤ est μ U noz2 p by linarith) 4]
  have hj : Integrable (fun p => 1+est μ U noz2 p^4) (μ.prod noise) :=
    (integrable_const _).add he.1
  have hi : Integrable (fun p => (1-va μ U (obs U p))^4) (μ.prod noise) := by
    have h1 := mest μ hu (show Measurable noz from measurable_snd)
    apply hj.mono' ((measurable_const.sub ((mest μ hu mn).sub (h1.pow_const 2))).pow_const 4).aestronglyMeasurable
    filter_upwards with p
    change ‖(1-va μ U (obs U p))^4‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1-va μ U (obs U p))^4)]
    exact hp p
  refine ⟨hi,(integral_mono hi hj hp).trans ?_⟩
  rw [integral_add (integrable_const _) he.1,integral_const,smul_eq_mul]
  have h4 := he.2
  simp only [noz2,← pow_mul,show 2*4=8 by rfl] at h4
  rw [(snd_moment μ 8).2,noise_eight] at h4
  simp only [Measure.real,Measure.prod_prod,← univ_prod_univ,measure_univ, mul_one] at *
  linarith

theorem noise_est_four (hμ : μ ≠ 0) (hm : μ.real univ ≤ 1) (hu : Measurable U) :
    Integrable (fun p => est μ U noz p ^ 4) (μ.prod noise) ∧
    (∫ p, est μ U noz p ^ 4 ∂μ.prod noise) ≤ 3 := by
  have h1 : Integrable (noz (Ω := Ω)) (μ.prod noise) := by
    simpa only [pow_one] using! (snd_moment μ 1).1
  obtain ⟨hi,h⟩ := contract_four hμ hu (show Measurable noz from measurable_snd) h1
    (snd_moment μ 2).1 (snd_moment μ 4).1
  exact ⟨hi,h.trans (by unfold noz;rw [(snd_moment μ 4).2,noise_four];linarith)⟩

theorem mixed_four (hμ : μ ≠ 0) (hu : Measurable U) (hd : Measurable D)
    (hb : ∀ᵐ x ∂μ, |D x| ≤ B) (h4 : (∫ x, D x ^4 ∂μ) ≤ a^4) :
    Integrable (fun p => est μ U (dz D) p ^ 4) (μ.prod noise) ∧
    (∫ p, est μ U (dz D) p ^ 4 ∂μ.prod noise) ≤ 3*a^4 := by
  have hi (n : ℕ) : Integrable (fun p => dz D p ^n) (μ.prod noise) := by
    simpa only [dz,mul_pow] using (int_pow hd hb n).mul_prod (noise_int n)
  obtain ⟨i,h⟩ := contract_four hμ hu (show Measurable (dz D) by unfold dz;fun_prop)
    (by simpa using hi 1) (hi 2) (hi 4)
  refine ⟨i,h.trans ?_⟩
  simp only [dz,mul_pow]
  rw [integral_prod_mul (fun x => D x^4) (fun z : ℝ => z^4),noise_four]
  linarith

theorem centered_two (hμ : μ ≠ 0) (hm : μ.real univ ≤ 1)
    (hu : Measurable U) (hd : Measurable D) (hb : ∀ᵐ x ∂μ, |D x| ≤ B)
    (h4 : (∫ x, D x ^4 ∂μ) ≤ a^4) :
    Bound (μ.prod noise) (est μ U (dc D)) (1.42*a) := by
  have hi : Integrable D μ := by simpa using int_pow hd hb 1
  have hi' : Integrable (dc D) (μ.prod noise) :=
    hi.mul_prod ((noise_int 2).sub (integrable_const 1))
  have hj : Integrable (fun p => dc D p ^ 2) (μ.prod noise) := by
    simpa only [dc,mul_pow] using (int_pow hd hb 2).mul_prod noise_center.1
  have he := cmul hd (measurable_const (a := (1:ℝ))) (int_pow hd hb 4)
    (ν := μ) (a := a) (by simp) (by
      simp only [one_pow,integral_const,smul_eq_mul,mul_one]
      exact (mul_le_of_le_one_right (by exact integral_nonneg (fun x => by simp;positivity)) hm).trans h4)
  have hl := he.sq
  simp only [mul_one] at hl
  have hm' : Measurable (dc D) := by unfold dc;fun_prop
  obtain ⟨i,h⟩ := contract hμ hu hm' hi' hj
  refine ⟨mest μ hu hm',i,h.trans ?_⟩
  simp only [dc,mul_pow]
  rw [integral_prod_mul (fun x => D x^2) (fun z : ℝ => (z^2-1)^2),noise_center.2]
  linarith [sq_nonneg a]

theorem velocity (hμ : μ ≠ 0) (hm : μ.real univ ≤ 1)
    (hu : Measurable U) (hd : Measurable D) (hb : ∀ᵐ x ∂μ, |D x| ≤ B)
    (ha : 0 ≤ a) (h4 : (∫ x, D x ^4 ∂μ) ≤ a^4) :
    Bound (μ.prod noise) (vel μ U D) (7*a) := by
  have h1 := mest μ hu (show Measurable noz from measurable_snd)
  have h2 := mest μ hu (show Measurable noz2 from measurable_snd.pow_const 2)
  obtain ⟨iv,hv⟩ := variance_four hμ hm hu
  obtain ⟨id',hd'⟩ := fmoment μ 4 (int_pow hd hb 4)
  have A : Bound (μ.prod noise) (fun p => (1-va μ U (obs U p))*D p.1) (3.22*a) := by
    apply cmul (measurable_const.sub (h2.sub (h1.pow_const 2))) (hd.comp measurable_fst) iv id'
    change (∫ p, (1-va μ U (obs U p))^4 ∂μ.prod noise)*(∫ p : Ω × ℝ, D p.1^4 ∂μ.prod noise) ≤ (3.22*a)^4
    rw [hd']
    have hn : 0 ≤ ∫ x, D x^4 ∂μ := integral_nonneg fun x => by simp;positivity
    have h := mul_le_mul hv h4 hn (by norm_num)
    linarith only [h,show 0 ≤ a^4 by positivity]
  obtain ⟨ig,hg⟩ := noise_est_four hμ hm hu
  obtain ⟨im,hz⟩ := mixed_four hμ hu hd hb h4
  have C : Bound (μ.prod noise) (fun p => est μ U noz p*est μ U (dz D) p) (1.74*a) := by
    apply cmul h1 (mest μ hu (by unfold dz;fun_prop)) ig im
    have hn : 0 ≤ ∫ p, est μ U (dz D) p^4 ∂μ.prod noise := integral_nonneg fun x => by simp;positivity
    linarith only [mul_le_mul hg hz hn (by norm_num),show 0 ≤ a^4 by positivity]
  exact (bsub (badd A (centered_two hμ hm hu hd hb h4) (by positivity) (by positivity)) C
    (by positivity) (by positivity)).weaken (by positivity) (by linarith)
end Wits.Gaussian.Transfer

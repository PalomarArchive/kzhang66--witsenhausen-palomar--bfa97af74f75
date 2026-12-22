/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ClipMix

@[expose] public section
/- Noise clipping error on either the full probability law or a restriction. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Transfer
open Reference
set_option maxHeartbeats 1200000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V D : Ω → ℝ} {F : Ω × ℝ → ℝ} {g : ℝ → ℝ}

variable {R a : ℝ} {G : Set Ω}
def tailRms (R : ℝ) := rms noise (excess R)
theorem excessInt (hr : 0 ≤ R) : Integrable (fun z => excess R z ^2) noise := by
  apply (noise_int 2).mono' (by apply Measurable.aestronglyMeasurable;unfold excess; fun_prop)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h : excess R z ≤ |z| := max_le (by linarith) (abs_nonneg _)
  exact (pow_le_pow_left₀ (le_max_right _ _) h 2).trans_eq (sq_abs z)

theorem unclip (hμ : μ ≠ 0) (hm : μ.real univ ≤ 1) (hu : Measurable U) (hr : 0 ≤ R) :
    Bound (μ.prod noise) (fun p => est μ U noz p - est μ U (clipZ R) p) (tailRms R) := by
  let F := fun p : Ω × ℝ => noz p - clipZ R p
  have mf : Measurable F := measurable_snd.sub (clip_meas R)
  have hi : Integrable F (μ.prod noise) := by
    have h : Integrable (noz (Ω := Ω)) (μ.prod noise) := by simpa only [pow_one] using! (snd_moment μ 1).1
    exact h.sub ((integrable_const R).mono' (clip_meas R).aestronglyMeasurable
      (.of_forall fun p => (Real.norm_eq_abs _).le.trans (clip_max hr p)))
  have e : (fun p => F p^2) = fun p => (1:ℝ)*excess R p.2^2 := by
    ext p
    rw [one_mul,← clip_err hr p,sq_abs];rfl
  have hq : Integrable (fun p => F p^2) (μ.prod noise) := by
    rw [e];exact (integrable_const (μ := μ) (1:ℝ)).mul_prod (excessInt hr)
  have eq : (fun p => est μ U noz p - est μ U (clipZ R) p) = est μ U F := by
    ext p
    let y := obs U p
    have h : lift μ U F y = lift μ U noz y - lift μ U (clipZ R) y := by
      rw [lift,lift,lift,← integral_sub (iz μ hu y) (clip_int μ hu hr y).1]
      apply integral_congr_ae
      filter_upwards with x
      simp only [wt,F,sub_mul]
    unfold est cond
    rw [← sub_div,h]
  rw [eq]
  obtain ⟨i,l⟩ := contract hμ hu mf hi hq
  refine ⟨mest μ hu mf,i,l.trans ?_⟩
  rw [e,integral_prod_mul (fun _ : Ω => (1:ℝ)) (fun z => excess R z^2),integral_const,smul_eq_mul,mul_one]
  have hn : 0 ≤ ∫ z, excess R z^2 ∂noise := integral_nonneg (fun _ => sq_nonneg _)
  rw [tailRms,rms,Real.sq_sqrt hn]
  exact mul_le_of_le_one_left hn hm

theorem keep_bound {f : Ω × ℝ → ℝ} (hg : MeasurableSet G)
    (hf : Bound ((μ.restrict G).prod noise) f a) : Bound (μ.prod noise) (keep G f) a := by
  rw [Measure.restrict_prod_eq_prod_univ] at hf
  have he : (fun p => keep G f p ^2) = (G ×ˢ (univ : Set ℝ)).indicator (fun p => f p^2) := by
    ext p;by_cases h : p ∈ G ×ˢ (univ : Set ℝ) <;> simp [keep,h]
  have hs : MeasurableSet (G ×ˢ (univ : Set ℝ)) := hg.prod MeasurableSet.univ
  refine ⟨hf.meas.indicator hs,by rw [he];exact (integrable_indicator_iff hs).mpr hf.int,?_⟩
  change (∫ p, keep G f p ^2 ∂μ.prod noise) ≤ _
  rw [he,integral_indicator hs]
  exact hf.sq

omit [MeasurableSpace Ω] in
theorem keep_sub (G : Set Ω) (f g : Ω × ℝ → ℝ) (p : Ω × ℝ) :
    keep G (fun q => f q-g q) p = keep G f p-keep G g p := by
  by_cases h : p ∈ G ×ˢ (univ : Set ℝ) <;> simp [keep,h]

theorem remove_event (hμ : μ ≠ 0) (hm : μ.real univ ≤ 1) (hg : MeasurableSet G)
    (hp : μ.restrict G ≠ 0) (hu : Measurable U) (hr : 0 ≤ R) :
    Bound (μ.prod noise) (fun p => est μ U noz p - keep G (est (μ.restrict G) U noz) p)
      (tailRms R + Real.sqrt 2*R*Real.sqrt (μ.real Gᶜ) + tailRms R) := by
  have hm' : (μ.restrict G).real univ ≤ 1 := by
    apply le_trans _ hm
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
  have ht : 0 ≤ tailRms R := Real.sqrt_nonneg _
  have h := bsub (badd (unclip hμ hm hu hr) (clip_mixture hμ hg hp hu hr) ht (by positivity))
    (keep_bound hg (unclip hp hm' hu hr)) (by positivity) ht
  simpa only [keep_sub,sub_add_sub_cancel,sub_sub_sub_cancel_right] using h
end Wits.Gaussian.Transfer

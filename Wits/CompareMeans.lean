/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ClipError

@[expose] public section
/- S17.1 on the product space, with the paper's Gaussian posterior. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Transfer
open Reference
set_option maxHeartbeats 1200000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V D : Ω → ℝ} {F : Ω × ℝ → ℝ} {g : ℝ → ℝ}

variable {R B a b : ℝ} {G : Set Ω}
def H (μ : Measure Ω) (U : Ω → ℝ) (p : Ω × ℝ) := post (μ.map U) (obs U p)
def fourth (μ : Measure Ω) (D : Ω → ℝ) := Real.sqrt (Real.sqrt (∫ x, D x^4 ∂μ))
theorem posterior_noise (μ : Measure Ω) [IsProbabilityMeasure μ] (hu : Measurable U) (p : Ω × ℝ) :
    H μ U p = obs U p - est μ U noz p := by
  let y := obs U p
  haveI : IsProbabilityMeasure (μ.map U) := (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  have he : den μ U y = unitFactor * Z (μ.map U) y := by
    rw [← density_eq,density,den]
    symm
    exact integral_map hu.aemeasurable
      (by apply Continuous.aestronglyMeasurable;unfold gaussianPDFReal;fun_prop)
  have hm : lift μ U noz y = unitFactor*(y*Z (μ.map U) y - M (μ.map U) y) := by
    rw [Z,M,← integral_const_mul,← integral_sub ((Zint _ y).const_mul _) (Mint _ y),
      ← integral_const_mul, integral_map hu.aemeasurable
        (by apply Continuous.aestronglyMeasurable; unfold W;fun_prop)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [wt,noz,kern,normalize]
    ring
  change post (μ.map U) y = y - lift μ U noz y / den μ U y
  rw [hm,he,post]
  have hz := (Zpos (μ.map U) y).ne'
  have hh := norm_pos.ne'
  field_simp
  ring

theorem comparison (hu : Measurable U) (hv : Measurable V)
    (hg : MeasurableSet G) (hp : μ G ≠ 0) (hb : ∀ᵐ x ∂μ.restrict G, |V x-U x| ≤ B)
    (hr : 0 ≤ R) (ha : 0 ≤ a) (h4 : (∫ x in G, (V x-U x)^4 ∂μ) ≤ a^4)
    (hb' : 0 ≤ b) (hd : Bound μ (fun x => V x - U x) b) :
    Bound (μ.prod noise) (fun p => H μ V p - H μ U p)
      (b+7*a+2*Real.sqrt 2*R*Real.sqrt (μ.real Gᶜ)+4*tailRms R) := by
  have hμ : μ ≠ 0 := Measure.measure_univ_pos.mp (by simp)
  have hG : μ.restrict G ≠ 0 := Measure.measure_univ_pos.mp (by
    rw [Measure.restrict_apply_univ]; exact pos_iff_ne_zero.mpr hp)
  have hm : μ.real univ ≤ 1 := by simp
  have hm' : (μ.restrict G).real univ ≤ 1 :=
    le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)) hm
  have Bv := remove_event hμ hm hg hG hv hr
  have Bu := remove_event hμ hm hg hG hu hr
  have Gd := keep_bound hg (good_path hG hm' hu hv hb ha h4)
  have ht : 0 ≤ tailRms R := Real.sqrt_nonneg _
  have N := bsub (badd Bv Gd (by positivity) (by positivity)) Bu (by positivity) (by positivity)
  have Bd : Bound (μ.prod noise) (fun p => V p.1-U p.1) b := by
    obtain ⟨i,h⟩ := fmoment μ 2 (D := fun x => V x-U x) hd.int
    exact ⟨hd.meas.comp measurable_fst,i,h.trans_le hd.sq⟩
  have h := bsub Bd N hb' (by positivity)
  convert h using 1
  · ext p
    simp only [posterior_noise μ hv,posterior_noise μ hu,keep_sub,obs]
    ring
  · ring

theorem lemma_S17_1_product (hu : Measurable U) (hv : Measurable V)
    (hi : Integrable (fun x => U x^2) μ) (hj : Integrable (fun x => V x^2) μ)
    (hg : MeasurableSet G) (hp : μ G ≠ 0) (hb : ∀ᵐ x ∂μ.restrict G, |V x-U x| ≤ B)
    (hr : 0 < R) :
    rms (μ.prod noise) (fun p => H μ V p - H μ U p) ≤
      rms μ (fun x => V x-U x) + 7*fourth μ (G.indicator (fun x => V x-U x)) +
      2*Real.sqrt 2*R*Real.sqrt (μ.real Gᶜ)+4*tailRms R := by
  have hd : Integrable (fun x => (V x-U x)^2) μ := by
    apply ((hi.add hj).const_mul (2:ℝ)).mono' ((hv.sub hu).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Pi.add_apply,Pi.sub_apply]
    linarith [sq_nonneg (V x+U x)]
  have h4 : (∫ x in G, (V x-U x)^4 ∂μ) ≤ fourth μ (G.indicator (fun x => V x-U x)) ^4 := by
    have e : (fun x => (G.indicator (fun x => V x-U x) x)^4) =
        G.indicator (fun x => (V x-U x)^4) := by
      ext x; by_cases hx : x ∈ G <;> simp [hx]
    rw [fourth,e,integral_indicator hg, show 4=2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun x => by simp;positivity)]
  have bn : 0 ≤ rms μ (fun x => V x-U x) := Real.sqrt_nonneg _
  have an : 0 ≤ fourth μ (G.indicator (fun x => V x-U x)) := Real.sqrt_nonneg _
  have tn : 0 ≤ tailRms R := Real.sqrt_nonneg _
  apply (comparison hu hv hg hp hb hr.le an h4 bn _).rms_le (by positivity)
  exact ⟨hv.sub hu,hd,(Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (V x-U x))).symm.le⟩
end Wits.Gaussian.Transfer

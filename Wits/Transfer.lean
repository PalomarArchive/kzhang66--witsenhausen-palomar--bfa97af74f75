/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CondMean

@[expose] public section
/- Lemma S17.1 on a common probability space. Independence is only of the
   specified triple. No independence assumption on U and V. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Transfer
open Reference
set_option maxHeartbeats 1200000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V D : Ω → ℝ} {F : Ω × ℝ → ℝ} {g : ℝ → ℝ}

def triple (U V : Ω → ℝ) (G : Set Ω) (x : Ω) : ℝ × ℝ × ℝ :=
  (U x,V x,G.indicator (fun _ => (1:ℝ)) x)
def estimate (μ : Measure Ω) (U Z₀ : Ω → ℝ) :=
  μ[U | MeasurableSpace.comap (fun x => U x + Z₀ x) inferInstance]
theorem lemma_S17_1 {Z₀ : Ω → ℝ} {G : Set Ω} {B R : ℝ}
    (hu : Measurable U) (hv : Measurable V) (hz : Measurable Z₀)
    (hi : Integrable (fun x => U x^2) μ) (hj : Integrable (fun x => V x^2) μ)
    (hg : MeasurableSet G) (hp : μ G ≠ 0) (hb : ∀ x ∈ G, |U x| ≤ B ∧ |V x| ≤ B)
    (hnoise : μ.map Z₀ = noise) (hind : IndepFun (triple U V G) Z₀ μ) (hr : 0 < R) :
    rms μ (fun x => estimate μ V Z₀ x - estimate μ U Z₀ x) ≤
      rms μ (fun x => V x-U x) + 7*fourth μ (G.indicator (fun x => V x-U x)) +
      2*Real.sqrt 2*R*Real.sqrt (μ.real Gᶜ)+4*tailRms R := by
  let X := triple U V G
  let P := μ.map X
  let S : ℝ × ℝ × ℝ → ℝ := Prod.fst
  let T : ℝ × ℝ × ℝ → ℝ := fun q => q.2.1
  let E : Set (ℝ × ℝ × ℝ) := {q | q.2.2 = 1}
  let w := fun x => (X x,Z₀ x)
  have mx : Measurable X := hu.prodMk (hv.prodMk (measurable_const.indicator hg))
  have mw : Measurable w := mx.prodMk hz
  have ms : Measurable S := measurable_fst
  have mt : Measurable T := measurable_fst.comp measurable_snd
  have me : MeasurableSet E := measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
  have he : X ⁻¹' E = G := by
    ext x;by_cases e : x ∈ G <;> simp [E,X,triple,e]
  haveI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff mx.aemeasurable).mpr inferInstance
  have hw : μ.map w = P.prod noise := by
    rw [← hnoise]
    exact (indepFun_iff_map_prod_eq_prod_map_map mx.aemeasurable hz.aemeasurable).mp hind
  have ism : Integrable (fun q => S q^2) P :=
    (integrable_map_measure (ms.pow_const 2).aestronglyMeasurable mx.aemeasurable).mpr hi
  have it : Integrable (fun q => T q^2) P :=
    (integrable_map_measure (mt.pow_const 2).aestronglyMeasurable mx.aemeasurable).mpr hj
  have pe : P E ≠ 0 := by unfold P; rw [Measure.map_apply mx me,he];exact hp
  have be : ∀ᵐ q ∂P.restrict E, |T q-S q| ≤ 2*B := by
    rw [show P.restrict E = (μ.restrict G).map X by rw [← he,← Measure.restrict_map mx me]]
    apply (ae_map_iff mx.aemeasurable (measurableSet_le (continuous_abs.measurable.comp (mt.sub ms)) measurable_const)).mpr
    filter_upwards [ae_restrict_mem hg] with x hx
    exact (abs_sub (V x) (U x)).trans (by linarith [(hb x hx).1,(hb x hx).2])
  have heq : rms μ (fun x => estimate μ V Z₀ x - estimate μ U Z₀ x) =
      rms (P.prod noise) (fun p => H P T p - H P S p) := by
    unfold rms
    congr 1
    have f := conditional_mean mw hw ms ism
    have g := conditional_mean mw hw mt it
    have eq := integral_map (μ := μ) mw.aemeasurable
      (((hmeas P mt).sub (hmeas P ms)).pow_const 2).aestronglyMeasurable
    rw [hw] at eq
    erw [eq]
    apply integral_congr_ae
    filter_upwards [f,g] with x hf hg'
    exact congrArg (fun z : ℝ => z^2) (congrArg₂ (fun a b : ℝ => a-b) hg'.symm hf.symm)
  rw [heq]
  apply (lemma_S17_1_product ms mt ism it me pe be hr).trans_eq
  have eq2 : rms P (fun q => T q-S q) = rms μ (fun x => V x-U x) := by
    unfold rms P
    erw [integral_map mx.aemeasurable ((mt.sub ms).pow_const 2).aestronglyMeasurable];rfl
  have eq4 : fourth P (E.indicator (fun q => T q-S q)) =
      fourth μ (G.indicator (fun x => V x-U x)) := by
    unfold fourth P
    erw [integral_map mx.aemeasurable (((mt.sub ms).indicator me).pow_const 4).aestronglyMeasurable]
    congr 2
    apply integral_congr_ae
    filter_upwards with x
    have e : X x ∈ E ↔ x ∈ G := by change x ∈ X ⁻¹' E ↔ _;rw [he]
    by_cases hx : x ∈ G
    · rw [indicator_of_mem (e.mpr hx),indicator_of_mem hx];rfl
    · rw [indicator_of_notMem (fun h => hx (e.mp h)),indicator_of_notMem hx]
  have eqp : P.real Eᶜ = μ.real Gᶜ := by
    unfold P Measure.real
    rw [Measure.map_apply mx me.compl,preimage_compl,he]
  rw [eq2,eq4,eqp]
end Wits.Gaussian.Transfer

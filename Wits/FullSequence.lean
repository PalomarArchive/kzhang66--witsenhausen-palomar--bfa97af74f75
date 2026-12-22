/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WeakLaw

@[expose] public section
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.Parameters
open Search
set_option maxHeartbeats 980000
variable (p : Parameters) {S h : ℕ → ℝ → ℝ} {Z : ℝ → ℝ}

def MeanLimit (S h : ℕ → ℝ → ℝ) :=
  ∃ T d, Admissible p.source T d ∧ Tendsto (fun n => p.mse (S n) (h n) T d) atTop (𝓝 0)

theorem limit_law_unique (hz : Measurable Z) (ha : ∀ n, Admissible p.source (S n) (h n))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hw : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n => ∫ x, f x ∂p.law Z (S n)) atTop (𝓝 (∫ x, f x ∂ν)))
    {k : ℕ → ℕ} (hk : StrictMono k) {r : Bits}
    (hs : ∀ᵐ x ∂p.source, Tendsto (fun n => S (k n) x) atTop (𝓝 (p.T r x))) :
    p.law Z (p.T r) = ν := by
  have hm := (p.decoded r).1.sig
  letI : IsProbabilityMeasure (p.law Z (p.T r)) := by
    unfold law
    refine (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
    fun_prop
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact tendsto_nhds_unique (p.law_test (S := S ∘ k) hz (fun n => (ha _).sig) hm
    (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs) f)
    ((hw f).comp hk.tendsto_atTop)

theorem weak_to_actions (hz : Measurable Z)
    (hi : ∀ U V, Measurable U → Measurable V → p.law Z U = p.law Z V →
      p.source.map U = p.source.map V)
    (ha : ∀ n, Admissible p.source (S n) (h n))
    (hc : Tendsto (fun n => p.cost (S n) (h n)) atTop (𝓝 p.optimum))
    (hw : WeakLimit (fun n => p.law Z (S n))) :
    ∃ r, Admissible p.source (p.T r) (p.d r) ∧ p.cost (p.T r) (p.d r) = p.optimum ∧
      Tendsto (fun n => p.mse (S n) (h n) (p.T r) (p.d r)) atTop (𝓝 0) := by
  obtain ⟨ν,hν,hl⟩ := hw
  obtain ⟨k,r,hk,hr,ho,hd,hs,_⟩ := p.lemma_2_1_actions ha hc
  have he := p.limit_law_unique hz ha hl hk hs
  refine ⟨r,hr,ho,?_⟩
  apply all_subsequences
  intro i hi'
  obtain ⟨j,t,hj,ht,_,hd',hs',hm,_⟩ := p.lemma_2_1_actions (S := S ∘ i) (h := h ∘ i)
    (fun n => ha _) (hc.comp hi'.tendsto_atTop)
  have he' := p.limit_law_unique hz ha hl (hi'.comp hj) hs'
  have hs0 := hi _ _ hr.sig ht.sig (he.trans he'.symm)
  have hd0 : p.d r = p.d t := by rw [hd,hd',hs0]
  have ht0 : p.T r = p.T t := by
    funext x
    have h1 := p.signal_last r x
    have h2 := p.signal_last t x
    rw [hd0] at h1
    exact le_antisymm (h2.2 _ h1.1) (h1.2 _ h2.1)
  rw [ht0,hd0]
  exact ⟨j,hj,hm⟩

theorem whole_sequence (ha : ∀ n, Admissible p.source (S n) (h n))
    (hc : Tendsto (fun n => p.cost (S n) (h n)) atTop (𝓝 p.optimum)) :
    (WeakLimit (fun n => p.law id (S n)) ↔ p.MeanLimit S h) ∧
    (WeakLimit (fun n => p.source.map (S n)) ↔ p.MeanLimit S h) := by
  have main (Z : ℝ → ℝ) (hz : Measurable Z)
      (hi : ∀ U V, Measurable U → Measurable V → p.law Z U = p.law Z V →
         p.source.map U = p.source.map V) :
      WeakLimit (fun n => p.law Z (S n)) ↔ p.MeanLimit S h := by
    constructor
    · intro hw
      obtain ⟨r,hr,_,hl⟩ := p.weak_to_actions hz hi ha hc hw
      exact ⟨_,_,hr,hl⟩
    rintro ⟨T,d,ht,hl⟩
    exact p.weak_of_mse hz ha ht hl
  refine ⟨main id measurable_id (fun _ _ => p.deconvolution),?_⟩
  have hz := main (fun _ => 0) measurable_const (by
    intro U V hu hv he
    rwa [p.law_zero hu,p.law_zero hv] at he)
  simp_rw [fun n => p.law_zero (ha n).sig] at hz
  exact hz
end Wits.Gaussian.Parameters

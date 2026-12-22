/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13CDFLoss

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit
def optimalLaw (p : Parameters) (ν : Measure ℝ) : Prop :=
  ∃ T d, Admissible p.source T d ∧ p.cost T d = p.optimum ∧ p.source.map T = ν

def comparisons (p : Parameters) (A B : ℝ → ℝ) :=
  {z : ℝ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ Integrable (fun x => x^2) ν ∧
    z = info p A ν - G p A B ν}

theorem ordered_optimal {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable (fun x => x^2) ν) :
    p.cost (Refit.ordered p ν) (p.fit (Refit.ordered p ν)) = p.optimum ↔ optimalLaw p ν := by
  have hu := ordered_signal p ν hi
  constructor
  · intro ho
    exact ⟨_,_,fit_ok hu,ho,ordered_law p ν⟩
  rintro ⟨T,d,ht,ho,hl⟩
  obtain ⟨r,hr,he⟩ := p.exact_optimal_rep ht ho
  have hc := (p.in_canonical hr).1
  have hm := (p.lemma_2_2 hc.1 hc.2.1 hc.2.2).2.2.2.1.monotone
  have he' : p.source.map (p.T r) = ν := (Measure.map_congr he.1).symm.trans hl
  have ha := signal_sq hc.1
  have hh := unique_order p hm ha
  rw [he'] at hh
  have hf : p.fit (Refit.ordered p ν) = p.fit (p.T r) := by
    unfold fit
    rw [Measure.map_congr hh]
  rw [hf,fixed_congr ha hu ha hh]
  exact hc.2.1

namespace Response
variable (h : Response p A B)
include h
theorem values_eq : comparisons p A B = lawValues p A B := by
  ext z
  constructor
  · rintro ⟨ν,hn,hi,hz⟩
    exact ⟨ν,hn,hi,by rwa [h.integrated_law hi]⟩
  rintro ⟨ν,hn,hi,hz⟩
  exact ⟨ν,hn,hi,by rwa [← h.integrated_law hi]⟩

theorem E5 :
    p.cost B (p.fit A)-p.optimum = sSup (comparisons p A B) ∧
    IsGreatest (comparisons p A B) (p.cost B (p.fit A)-p.optimum) := by
  rw [h.values_eq]
  exact E5_with_ordered_loss h.input B

theorem criterion (he : A =ᵐ[p.source] B) :
    p.cost A (p.fit A) = p.optimum ↔
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → Integrable (fun x => x^2) ν →
        info p A ν ≤ G p A B ν := by
  rw [law_test h.input h.output he]
  exact forall_congr' fun ν => forall_congr' fun hn => forall_congr' fun hi => by
    rw [h.integrated_law hi]

theorem tight (he : A =ᵐ[p.source] B) (ho : p.cost A (p.fit A) = p.optimum)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable (fun x => x^2) ν) :
    info p A ν = G p A B ν ↔ optimalLaw p ν := by
  rw [← h.integrated_law hi,law_equality h.input h.output he ho hi,ordered_optimal hi]
end Response

theorem proposition_E2 (ha : Signal p A) :
    ∃ B, Response p A B ∧
      (∀ ν : Measure ℝ, IsProbabilityMeasure ν → Integrable (fun x => x^2) ν →
        p.cost (Refit.ordered p ν) (p.fit A)-p.cost B (p.fit A) = G p A B ν ∧
        p.k^2*p.σ*Real.sqrt (2*Real.pi)*(∫ v, (cdf ν v-mass p B v)^2) ≤ G p A B ν) ∧
      p.cost B (p.fit A)-p.optimum = sSup (comparisons p A B) ∧
      (A =ᵐ[p.source] B →
        (p.cost A (p.fit A) = p.optimum ↔
          ∀ ν : Measure ℝ, IsProbabilityMeasure ν → Integrable (fun x => x^2) ν →
            info p A ν ≤ G p A B ν) ∧
        (p.cost A (p.fit A) = p.optimum → ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
          Integrable (fun x => x^2) ν → (info p A ν = G p A B ν ↔ optimalLaw p ν))) := by
  obtain ⟨B,h⟩ := response_exists ha
  exact ⟨B,h,fun _ _ hi => h.E4 hi,h.E5.1,fun he =>
    ⟨h.criterion he,fun ho _ _ hi => h.tight he ho hi⟩⟩
end Refit

end Wits.Gaussian.V13

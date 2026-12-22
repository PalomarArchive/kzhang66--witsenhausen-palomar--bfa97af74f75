/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13Ordered

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit
def info (p : Parameters) (A : ℝ → ℝ) (ν : Measure ℝ) :=
  ∫ y, (post ν y-p.fit A y)^2*density ν y

def orderedLoss (p : Parameters) (A B : ℝ → ℝ) (ν : Measure ℝ) :=
  loss p A B (ordered p ν)

def lawValues (p : Parameters) (A B : ℝ → ℝ) :=
  {z : ℝ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ Integrable (fun x => x^2) ν ∧
    z = info p A ν - orderedLoss p A B ν}

theorem gain_info (p : Parameters) (A : ℝ → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    gain p A (ordered p ν) = info p A ν := by
  simp only [gain,info,fit,ordered_law]

theorem fixed_congr (ha : Signal p A) (ht : Signal p T) (hu : Signal p U)
    (he : T =ᵐ[p.source] U) : p.cost T (p.fit A) = p.cost U (p.fit A) := by
  unfold cost
  rw [J_row (fitted_cross ht ha),J_row (fitted_cross hu ha)]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

theorem lawValues_eq (ha : Signal p A) (B : ℝ → ℝ) : lawValues p A B = values p A B := by
  ext z
  constructor
  · rintro ⟨ν,hν,hi,rfl⟩
    exact ⟨ordered p ν,ordered_signal p ν hi,ordered_mono ν p,by rw [gain_info];rfl⟩
  rintro ⟨T,ht,hm,rfl⟩
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.aemeasurable).mpr inferInstance
  have hi := (signal_moment p.source_moment.1 (fit_ok ht)).2.1
  refine ⟨p.source.map T,inferInstance,hi,?_⟩
  rw [orderedLoss,loss,loss,fixed_congr ha (ordered_signal p _ hi) ht (unique_order p hm ht)]
  rfl

theorem E5_with_ordered_loss (ha : Signal p A) (B : ℝ → ℝ) :
    p.cost B (p.fit A)-p.optimum = sSup (lawValues p A B) ∧
    IsGreatest (lawValues p A B) (p.cost B (p.fit A)-p.optimum) := by
  rw [lawValues_eq ha]
  exact ⟨E5_ordered ha B,maximum ha B⟩

theorem law_identity (ha : Signal p A) (B : ℝ → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable (fun x => x^2) ν) :
    p.cost (ordered p ν) (p.fit (ordered p ν)) =
      p.cost B (p.fit A)+orderedLoss p A B ν-info p A ν := by
  rw [cost_identity ha (ordered_signal p ν hi) B,gain_info]
  rfl

theorem law_test (ha : Signal p A) (hb : Signal p B) (he : A =ᵐ[p.source] B) :
    p.cost A (p.fit A) = p.optimum ↔
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → Integrable (fun x => x^2) ν →
        info p A ν ≤ orderedLoss p A B ν := by
  have hg := (E5_with_ordered_loss ha B).2
  have hc := fixed_congr ha ha hb he
  constructor
  · intro h ν hn hi
    have hh := hg.2 (show info p A ν-orderedLoss p A B ν ∈ lawValues p A B from
      ⟨ν,hn,hi,rfl⟩)
    linarith
  intro h
  obtain ⟨ν,hn,hi,hz⟩ := hg.1
  have hlow : p.optimum ≤ p.cost A (p.fit A) := cost_lower p.Kpos (fit_ok ha)
  linarith only [h ν hn hi,hc,hlow,hz]

theorem law_equality (ha : Signal p A) (hb : Signal p B) (he : A =ᵐ[p.source] B)
    (ho : p.cost A (p.fit A) = p.optimum) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable (fun x => x^2) ν) :
    info p A ν = orderedLoss p A B ν ↔
      p.cost (ordered p ν) (p.fit (ordered p ν)) = p.optimum := by
  have hc := fixed_congr ha ha hb he
  have h := law_identity ha B hi
  constructor <;> intro hh <;> linarith
end Refit

end Wits.Gaussian.V13

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Proposal
public import Wits.V13E14

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Refit
def gain (p : Parameters) (A U : ℝ → ℝ) :=
  ∫ y, (p.fit U y-p.fit A y)^2*density (p.source.map U) y

def loss (p : Parameters) (A B U : ℝ → ℝ) :=
  p.cost U (p.fit A) - p.cost B (p.fit A)

def values (p : Parameters) (A B : ℝ → ℝ) :=
  {z : ℝ | ∃ U, Signal p U ∧ Monotone U ∧ z = gain p A U - loss p A B U}

theorem refit_saving (ha : Signal p A) (hu : Signal p U) :
    p.cost U (p.fit A) = p.cost U (p.fit U) + gain p A U := by
  have he : p.cost U (p.fit A) = p.cost U (p.fit U) +
      ∫ y, (p.fit A y-p.fit U y)^2*density (p.source.map U) y :=
    projection_formula p.source_moment.1 (fitted_cross hu ha) _
  rw [he,gain]
  congr 1
  exact integral_congr_ae (.of_forall fun _ => by ring)

theorem cost_identity (ha : Signal p A) (hu : Signal p U) (B : ℝ → ℝ) :
    p.cost U (p.fit U) = p.cost B (p.fit A)+loss p A B U-gain p A U := by
  unfold loss
  linarith only [refit_saving ha hu]

theorem gain_le (ha : Signal p A) (hu : Signal p U) (B : ℝ → ℝ) :
    gain p A U - loss p A B U ≤ p.cost B (p.fit A)-p.optimum := by
  have he : p.optimum ≤ p.cost U (p.fit U) := cost_lower p.Kpos (fit_ok hu)
  linarith only [he,cost_identity ha hu B]

theorem exists_ordered (p : Parameters) :
    ∃ U, Signal p U ∧ Monotone U ∧ p.cost U (p.fit U) = p.optimum := by
  obtain ⟨T,ht⟩ := Trace.pair_exists p
  exact ⟨T,signal_sq ht.1,(p.lemma_2_2 ht.1 ht.2.1 ht.2.2.1).2.2.2.1.monotone,ht.2.1⟩

theorem maximum (ha : Signal p A) (B : ℝ → ℝ) :
    IsGreatest (values p A B) (p.cost B (p.fit A)-p.optimum) := by
  constructor
  · obtain ⟨U,hu,hm,he⟩ := exists_ordered p
    exact ⟨U,hu,hm,by linarith only [cost_identity ha hu B,he]⟩
  rintro z ⟨U,hu,_,rfl⟩
  exact gain_le ha hu B

theorem E5_ordered (ha : Signal p A) (B : ℝ → ℝ) :
    p.cost B (p.fit A)-p.optimum = sSup (values p A B) :=
  (maximum ha B).csSup_eq.symm

theorem gain_test (ha : Signal p A) :
    p.cost A (p.fit A) = p.optimum ↔
      ∀ U, Signal p U → Monotone U → gain p A U ≤ loss p A A U := by
  constructor
  · intro he U hu _
    linarith only [gain_le ha hu A,he]
  intro h
  obtain ⟨U,hu,hm,he⟩ := (maximum ha A).1
  have hl : p.optimum ≤ p.cost A (p.fit A) := cost_lower p.Kpos (fit_ok ha)
  linarith only [h U hu hm,he,hl]

theorem equal_test (ha : Signal p A) (hu : Signal p U)
    (he : p.cost A (p.fit A) = p.optimum) :
    gain p A U = loss p A A U ↔ p.cost U (p.fit U) = p.optimum := by
  constructor <;> intro hh <;> linarith only [cost_identity ha hu A,he,hh]

theorem better_law (ha : Signal p A) :
    p.optimum < p.cost A (p.fit A) ↔
      ∃ U, Signal p U ∧ Monotone U ∧ loss p A A U < gain p A U := by
  constructor
  · intro h
    obtain ⟨U,hu,hm,he⟩ := (maximum ha A).1
    exact ⟨U,hu,hm,by linarith⟩
  rintro ⟨U,hu,_,he⟩
  linarith only [he,gain_le ha hu A]
end Refit

end Wits.Gaussian.V13

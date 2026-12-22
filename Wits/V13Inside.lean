/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13Sublevel
public import Wits.V13Tail

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Tail
open Refit

theorem nested_cut (hu : Monotone U) (ht : Monotone T) (v : ℝ) :
    (∀ x, testLevel U v x ≤ testLevel T v x) ∨ (∀ x, testLevel T v x ≤ testLevel U v x) := by
  by_contra! h
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
  unfold testLevel at hx hy
  split_ifs at hx hy <;> first | (exfalso; norm_num at hx; done) | (exfalso; norm_num at hy; done) | skip
  rcases le_total x y with he|he
  · exact absurd ((ht he).trans (by assumption)) (by assumption)
  · exact absurd ((hu he).trans (by assumption)) (by assumption)

def part (p : Parameters) (I : Set ℝ) (U : ℝ → ℝ) (v : ℝ) :=
  ∫ x in I, testLevel U v x ∂p.source

theorem part_mono (hu : Monotone U) (p : Parameters) (I : Set ℝ) :
    Monotone (part p I U) := by
  intro v w hv
  apply integral_mono (level_id hu.measurable p v).1.integrableOn (level_id hu.measurable p w).1.integrableOn
  intro x
  simp only [testLevel]
  split_ifs <;> norm_num
  exact absurd (le_trans (by assumption) hv) (by assumption)

theorem part_diff (hu : Monotone U) (ht : Monotone T) (p : Parameters) (I : Set ℝ) (v : ℝ) :
    part p I U v-part p I T v = ∫ x in I, testLevel U v x-testLevel T v x ∂p.source :=
  (integral_sub (level_id hu.measurable p v).1.integrableOn
    (level_id ht.measurable p v).1.integrableOn).symm

theorem restricted_one (hu : Monotone U) (ht : Monotone T) (p : Parameters) (I : Set ℝ) (v : ℝ)
    (h : ∀ x, testLevel T v x ≤ testLevel U v x) :
    |part p I U v-part p I T v| ≤ |mass p U v-mass p T v| := by
  have h1 := level_id hu.measurable p v
  have h2 := level_id ht.measurable p v
  rw [part_diff hu ht,← h1.2,← h2.2,← integral_sub h1.1 h2.1,
    abs_of_nonneg (integral_nonneg fun x => sub_nonneg.mpr (h x))]
  exact le_trans (setIntegral_le_integral (h1.1.sub h2.1)
    (.of_forall fun x => sub_nonneg.mpr (h x))) (le_abs_self _)

def coeff (p : Parameters) (I : Set ℝ) (U T : ℝ → ℝ) (b v : ℝ) :=
  (part p I U v-part p I T v)/b

theorem coeff_bound (hu : Monotone U) (ht : Monotone T) (p : Parameters) (I : Set ℝ)
    (hb : 0 < b) (v : ℝ) :
    b*|coeff p I U T b v| ≤ |mass p U v-mass p T v| := by
  rw [coeff,abs_div,abs_of_pos hb,mul_div_cancel₀ _ hb.ne']
  rcases nested_cut hu ht v with h|h
  · rw [abs_sub_comm,abs_sub_comm (mass p U v)]
    exact restricted_one ht hu p I v h
  exact restricted_one hu ht p I v h
end Tail

end Wits.Gaussian.V13

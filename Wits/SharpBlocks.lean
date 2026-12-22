/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpUniform

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {a t : ℝ} {w : ℝ → ℝ}

def loB (a t : ℝ) := Ico (a-t) a
def hiB (a t : ℝ) := Ico a (a+t)
def partB (a t : ℝ) := loB a t ∪ hiB a t

def legal (a t : ℝ) := 0 ≤ t ∧ 0 < a-t ∧ a+t < 1

theorem splitB (a t : ℝ) : Disjoint (loB a t) (hiB a t) :=
  disjoint_left.mpr fun _ hx hy => (not_le.mpr hx.2) hy.1

theorem measB (a t : ℝ) : MeasurableSet (partB a t) :=
  measurableSet_Ico.union measurableSet_Ico

theorem withinB (ht : legal a t) : partB a t ⊆ unitI := by
  rintro x (hx|hx) <;> exact ⟨by linarith [ht.1,ht.2.1,hx.1],by linarith [ht.1,ht.2.2,hx.2]⟩

theorem forwardB (a t : ℝ) : MeasurePreserving (fun x => x+t)
    (volume.restrict (loB a t)) (volume.restrict (hiB a t)) := by
  have he : (fun x => x+t) ⁻¹' hiB a t = loB a t := by
    ext x
    simp only [mem_preimage,hiB,loB,mem_Ico]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [← he]
  exact (measurePreserving_add_right volume t).restrict_preimage measurableSet_Ico

theorem backwardB (a t : ℝ) : MeasurePreserving (fun x => x+(-t))
    (volume.restrict (hiB a t)) (volume.restrict (loB a t)) := by
  have he : (fun x => x+(-t)) ⁻¹' loB a t = hiB a t := by
    ext x
    simp only [mem_preimage,hiB,loB,mem_Ico]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [← he]
  exact (measurePreserving_add_right volume (-t)).restrict_preimage measurableSet_Ico

def flipB (a t : ℝ) (x : ℝ) :=
  if x ∈ Ico (a-t) a then x+t else if x ∈ Ico a (a+t) then x+(-t) else x

theorem flip_low {x : ℝ} (hx : x ∈ loB a t) : flipB a t x = x+t := if_pos hx
theorem flip_high {x : ℝ} (hx : x ∈ hiB a t) : flipB a t x = x+(-t) := by
  rw [flipB,if_neg (show x ∉ Ico (a-t) a from fun h => disjoint_left.mp (splitB a t) h hx),if_pos (show x ∈ Ico a (a+t) from hx)]
theorem flip_none {x : ℝ} (hx : x ∉ partB a t) : flipB a t x = x := by
  rw [flipB,if_neg (show x ∉ Ico (a-t) a from fun h => hx (.inl h)),if_neg (show x ∉ Ico a (a+t) from fun h => hx (.inr h))]
theorem flip_meas (a t : ℝ) : Measurable (flipB a t) :=
  Measurable.ite measurableSet_Ico (measurable_id.add_const _)
    (Measurable.ite measurableSet_Ico (measurable_id.add_const _) measurable_id)

theorem block_decomp (ht : legal a t) :
    U.restrict (partB a t) = volume.restrict (loB a t)+volume.restrict (hiB a t) := by
  rw [U,Measure.restrict_restrict_of_subset (withinB ht),partB,
    Measure.restrict_union (splitB a t) measurableSet_Ico]

theorem flip_push (ht : legal a t) : MeasurePreserving (flipB a t) U U := by
  have hm := flip_meas a t
  refine ⟨hm,?_⟩
  have h1 : (volume.restrict (loB a t)).map (flipB a t) = volume.restrict (hiB a t) :=
    (Measure.map_congr ((ae_restrict_mem measurableSet_Ico).mono (fun _ h => flip_low h))).trans
      (forwardB a t).map_eq
  have h2 : (volume.restrict (hiB a t)).map (flipB a t) = volume.restrict (loB a t) :=
    (Measure.map_congr ((ae_restrict_mem measurableSet_Ico).mono (fun _ h => flip_high h))).trans
      (backwardB a t).map_eq
  have h3 : (U.restrict (partB a t)ᶜ).map (flipB a t) = U.restrict (partB a t)ᶜ :=
    (Measure.map_congr (g := id) ((ae_restrict_mem (measB a t).compl).mono
      (fun _ h => flip_none h))).trans Measure.map_id
  conv => lhs;arg 2;rw [← Measure.restrict_add_restrict_compl (μ := U) (measB a t)]
  rw [Measure.map_add _ _ hm,h3,block_decomp ht,Measure.map_add _ _ hm,h1,h2,
    add_comm (volume.restrict (hiB a t)),← block_decomp ht,
    Measure.restrict_add_restrict_compl (measB a t)]

end Wits.Gaussian.Sharp

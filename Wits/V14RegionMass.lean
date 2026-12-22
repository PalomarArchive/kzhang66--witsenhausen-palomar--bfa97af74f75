/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14InnerCore
public import Wits.V14RegionBound

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search V13.Design
variable {p : Parameters} {T S H : ℝ → ℝ} {K : Set ℝ}
variable {a b t w ε δ : ℝ} {C : Finset ℝ}
variable {α x : ℝ} {I : Set ℝ}
open V13.Design.Mesh
variable {U Hs : ℕ → ℝ → ℝ} {D : ℕ → Finset ℝ} {F : ℝ → ℝ}
variable {M : ℕ → ℕ} {B z : ℝ}
open scoped Classical
variable {J : Set ℝ} {c d q : ℝ}

def tile (T : ℝ → ℝ) (I : Set ℝ) (j : ℕ) := bendCore T j ∩ innerCore I j
def tileMass (p : Parameters) (T : ℝ → ℝ) (I : Set ℝ) (j : ℕ) :=
  ∫ x in tile T I j, Mesh.weight p T x

theorem tile_compact (T : ℝ → ℝ) (I : Set ℝ) (j : ℕ) : IsCompact (tile T I j) :=
  (bendCore_compact T j).inter (innerCore_compact I j)

theorem tile_exhaust (ht : T ∈ p.canonical) (hi : Integrable (Mesh.weight p T))
    (hI : MeasurableSet I) (hf : (frontier I).Finite) :
    Tendsto (tileMass p T I) atTop (𝓝 (∫ x in I, Mesh.weight p T x)) := by
  unfold tileMass
  simp_rw [← integral_indicator (tile_compact T I _).measurableSet]
  rw [← integral_indicator hI]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖Mesh.weight p T x‖)
    (.of_forall fun n => (hi.indicator (tile_compact T I n).measurableSet).aestronglyMeasurable)
    (.of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _) hi.norm
  filter_upwards [clear_ae ht,inner_ae hf] with x hx he
  change (x ∈ interior I) ↔ (x ∈ I) at he
  apply tendsto_const_nhds.congr'
  by_cases h : x ∈ I
  · by_cases hc : x ∈ curved T
    · have h' : x ∈ interior I := he.mpr h
      rw [← innerCore_union] at h'
      rw [← bendCore_union] at hc
      obtain ⟨i,hi⟩ := mem_iUnion.mp h'
      obtain ⟨j,hj⟩ := mem_iUnion.mp hc
      filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with n hn hn'
      have ht : x ∈ tile T I n := ⟨bendCore_inc T hn' hj,innerCore_inc I hn hi⟩
      rw [indicator_of_mem ht,indicator_of_mem h]
    · refine .of_forall fun n => ?_
      have hn : x ∉ tile T I n := fun hh => hc (bendCore_curved _ n hh.1)
      simp only [indicator_of_notMem hn,indicator_of_mem h,curvature_zero p hx hc]
  · refine .of_forall fun n => ?_
    have hn : x ∉ tile T I n := fun hh => h (interior_subset (innerCore_interior I n hh.2))
    simp only [indicator_of_notMem hn,indicator_of_notMem h]

def cutShare (m : ℕ) (C : Finset ℝ) (I : Set ℝ) :=
  ((inRegion C I).card:ℝ) / m

theorem share_in_unit {m : ℕ} (h : C.card ≤ m) (I : Set ℝ) :
    cutShare m C I ∈ Icc (0:ℝ) 1 := by
  unfold cutShare
  have hc := (Finset.card_filter_le C (· ∈ I)).trans h
  exact ⟨by positivity,div_le_one_of_le₀
    (show ((inRegion C I).card:ℝ) ≤ m by exact_mod_cast hc) (by positivity)⟩

theorem share_le_compl {m : ℕ} (h : C.card ≤ m) (I : Set ℝ) :
    cutShare m C Iᶜ ≤ 1 - cutShare m C I := by
  rw [le_sub_iff_add_le',cutShare,cutShare,← add_div,← Nat.cast_add,region_count]
  exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)

end Wits.Gaussian.V14

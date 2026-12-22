/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14CompactRate
public import Wits.V14BendExhaust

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

theorem weight_supported (ht : T ∈ p.canonical) :
    (curved T).indicator (Mesh.weight p T) =ᵐ[volume] Mesh.weight p T := by
  filter_upwards [clear_ae ht] with x hx
  by_cases h : x ∈ curved T
  · exact indicator_of_mem h _
  rw [indicator_of_notMem h,curvature_zero p hx h]

theorem weight_integrable_of (ht : T ∈ p.canonical)
    (hh : ∀ n, (∫ x in bendCore T n, Mesh.weight p T x) ≤ B) :
    Integrable (Mesh.weight p T) := by
  have hi : IntegrableOn (Mesh.weight p T) (curved T) := by
    have hp : 0 ≤ᵐ[volume.restrict (curved T)] Mesh.weight p T := by
      filter_upwards [ae_restrict_mem (curved_open T).measurableSet] with x hx
      exact (weight_regular p hx.1).1
    refine ⟨(weight_meas p T).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩
    rw [← bendCore_union,setLIntegral_iUnion_of_directed _ (bendCore_inc T).directed_le]
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := B))
    apply iSup_le
    intro n
    have hp' : 0 ≤ᵐ[volume.restrict (bendCore T n)] Mesh.weight p T := by
      filter_upwards [ae_restrict_mem (bendCore_compact T n).measurableSet] with x hx
      exact (weight_regular p (bendCore_curved T n hx).1).1
    rw [← ofReal_integral_eq_lintegral_ofReal
      (weight_compact p (bendCore_compact T n) (bendCore_curved T n)) hp']
    exact ENNReal.ofReal_le_ofReal (hh n)
  exact (hi.integrable_indicator (curved_open T).measurableSet).congr (weight_supported ht)

theorem weight_exhaust (ht : T ∈ p.canonical) (hi : Integrable (Mesh.weight p T)) :
    Tendsto (fun n => ∫ x in bendCore T n, Mesh.weight p T x) atTop (𝓝 (Mesh.massW p T)) := by
  unfold Mesh.massW
  simp_rw [← integral_indicator (bendCore_compact T _).measurableSet]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖Mesh.weight p T x‖)
    (.of_forall fun n => (hi.indicator (bendCore_compact T n).measurableSet).aestronglyMeasurable)
    (.of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _) hi.norm
  filter_upwards [clear_ae ht] with x hx
  by_cases h : x ∈ curved T
  · rw [← bendCore_union] at h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono
      (fun _ hm => (indicator_of_mem (bendCore_inc T hm hn) _).symm))
  exact tendsto_const_nhds.congr' (.of_forall fun n => by
    change Mesh.weight p T x = (bendCore T n).indicator (Mesh.weight p T) x
    rw [indicator_of_notMem (fun hc => h (bendCore_curved T n hc)),curvature_zero p hx h])

end Wits.Gaussian.V14

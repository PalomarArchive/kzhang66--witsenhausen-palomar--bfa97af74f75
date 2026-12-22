/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14GlobalLower
public import Wits.FineContact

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

theorem open_between (hI : OrdConnected I) {x y z : ℝ}
    (hx : x ∈ closure I) (hz : z ∈ closure I) (hxy : x < y) (hyz : y < z) :
    y ∈ interior I := by
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff.mp hx (Iio y) isOpen_Iio hxy
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff.mp hz (Ioi y) isOpen_Ioi hyz
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
    (Ioo_mem_nhds (show u < y from hu) (show y < v from hv))
    (Ioo_subset_Icc_self.trans (hI.out hu' hv')))

theorem finite_boundary (hI : OrdConnected I) : (frontier I).Finite := by
  let A := {x | IsLeast (closure I) x}
  let B := {x | IsGreatest (closure I) x}
  have hA : A.Subsingleton := fun _ hx _ hy => IsLeast.unique hx hy
  have hB : B.Subsingleton := fun _ hx _ hy => IsGreatest.unique hx hy
  apply (hA.finite.union hB.finite).subset
  intro y hy
  by_cases hx : ∀ x ∈ closure I, y ≤ x
  · exact Or.inl ⟨hy.1,fun _ hu => hx _ hu⟩
  push_neg at hx
  obtain ⟨x,hx,hxy⟩ := hx
  exact Or.inr ⟨hy.1,fun z hz => le_of_not_gt
    (fun hyz => hy.2 (open_between hI hx hz hxy hyz))⟩

theorem inner_ae (h : (frontier I).Finite) : interior I =ᵐ[volume] I := by
  have hf : ∀ᵐ x, x ∉ frontier I := by
    have hsimpa := h.measure_zero (volume : Measure ℝ)
    try simp only [ae_iff,not_not] at hsimpa ⊢
    exact hsimpa
  filter_upwards [hf] with x hx
  exact ⟨fun h' => interior_subset h',fun h' =>
    by_contra fun hi => hx ⟨subset_closure h',hi⟩⟩

end Wits.Gaussian.V14

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14LocalProfile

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

theorem glue_intervals {P : ℝ → ℝ → Prop} (hab : a < b)
    (join : ∀ l r t : ℝ, l < t → t < r → P l t → P t r → P l r)
    (patch : ∀ x ∈ Icc a b, ∃ V ∈ 𝓝 x, ∀ l r : ℝ, l < r → Icc l r ⊆ V → P l r) :
    P a b := by
  let c := {V : Set ℝ | IsOpen V ∧ ∀ l r : ℝ, l < r → Icc l r ⊆ V → P l r}
  have hcov : Icc a b ⊆ ⋃₀ c := by
    intro x hx
    obtain ⟨V,hV,h⟩ := patch x hx
    obtain ⟨W,hw,hwo,hx⟩ := mem_nhds_iff.mp hV
    exact mem_sUnion.mpr ⟨W,⟨hwo,fun l r h' h'' => h l r h' (h''.trans hw)⟩,hx⟩
  have hopen : ∀ t ∈ c, IsOpen t := fun _ h => h.1
  obtain ⟨δ,hδ,hc⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_Icc hopen hcov
  have single (l r : ℝ) (h : l < r) (hl : l ∈ Icc a b) (hd : r-l ≤ δ/2) : P l r := by
    obtain ⟨V,hV,h⟩ := hc l hl
    refine hV.2 l r (by linarith) (Subset.trans ?_ h)
    intro x hx
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2]
  obtain ⟨N,hN⟩ := exists_nat_gt ((b-a)/(δ/2))
  have aux (n : ℕ) (l : ℝ) (hl : l ∈ Icc a b) (hb : l < b) (hd : b-l ≤ n*(δ/2)) :
      P l b := by
    induction n generalizing l with
    | zero => simp at hd; linarith
    | succ n ih =>
      by_cases hh : b-l ≤ δ/2
      · exact single l b hb hl hh
      have h' : l+δ/2 < b := by linarith
      apply join l b (l+δ/2) (by linarith) h'
      · exact single _ _ (by linarith) hl (by linarith)
      · exact ih _ ⟨by linarith [hl.1],h'.le⟩ h' (by push_cast at hd;linarith)
  exact aux N a ⟨le_rfl,hab.le⟩ hab ((div_lt_iff₀ (by positivity : (0:ℝ)<δ/2)).mp hN).le

end Wits.Gaussian.V14

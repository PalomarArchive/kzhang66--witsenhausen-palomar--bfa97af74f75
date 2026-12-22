/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Curved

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

theorem profile_slack (p : Parameters) (h : x ∈ curved T) (ha : α ∈ Ioo (0:ℝ) 1) :
    ∃ η > (0:ℝ), η < factor p T x ∧ η < bend T x ∧
    (α * (Mesh.weight p T x + η))^5 < α^3 * (factor p T x - η) * (bend T x - η)^2 := by
  have hf := factor_pos p h.1
  have hb := h.2
  have h1 : (α * (Mesh.weight p T x + 0))^5 < α^3 * (factor p T x - 0) * (bend T x - 0)^2 := by
    rw [add_zero,sub_zero,sub_zero,mul_pow,(weight_regular p h.1).2,mul_assoc]
    exact mul_lt_mul_of_pos_right
      (show α^5 < α^3 by
        nlinarith only [mul_lt_mul_of_pos_left (mul_lt_one_of_nonneg_of_lt_one_left
          ha.1.le ha.2 ha.2.le) (pow_pos ha.1 3)]) (mul_pos hf (pow_pos hb 2))
  have h2 : ∀ᶠ η in 𝓝 (0:ℝ), (α * (Mesh.weight p T x + η))^5 <
      α^3 * (factor p T x - η) * (bend T x - η)^2 :=
    (isOpen_lt
      (show Continuous (fun η : ℝ => (α * (Mesh.weight p T x + η))^5) by fun_prop)
      (show Continuous (fun η : ℝ => α^3 * (factor p T x - η) * (bend T x - η)^2)
        by fun_prop)).mem_nhds h1
  have h3 : ∀ᶠ η in 𝓝 (0:ℝ), η < factor p T x ∧ η < bend T x ∧
      (α * (Mesh.weight p T x + η))^5 < α^3 * (factor p T x - η) * (bend T x - η)^2 :=
    (gt_mem_nhds hf).and ((gt_mem_nhds hb).and h2)
  exact ((show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin).and (h3.filter_mono nhdsWithin_le_nhds)).exists

theorem small_profile (p : Parameters) (h : x ∈ curved T) (ha : α ∈ Ioo (0:ℝ) 1) :
    ∃ V ∈ 𝓝 x, V ⊆ clear T ∧ ∃ L > (0:ℝ),
      (∀ y ∈ V, Mesh.weight p T y ≤ L) ∧
      ∀ I : Set ℝ, I.Nonempty → I ⊆ V → 0 < curvatureFloor T I ∧
      (α*L)^5 ≤ 720 * cellRate p T I (1-α) := by
  obtain ⟨η,he,hf,hb,hw⟩ := profile_slack p h ha
  have h1 := (weight_cont p h.1).eventually (gt_mem_nhds
    (show Mesh.weight p T x < Mesh.weight p T x + η by linarith))
  have h2 := (factor_cont p h.1).eventually (lt_mem_nhds
    (show factor p T x - η < factor p T x by linarith))
  have h3 := (bend_cont h.1).eventually (lt_mem_nhds
    (show bend T x - η < bend T x by linarith))
  let V := clear T ∩ {y | Mesh.weight p T y < Mesh.weight p T x + η ∧
    factor p T x - η < factor p T y ∧ bend T x - η < bend T y}
  refine ⟨V,inter_mem ((clear_open T).mem_nhds h.1) (h1.and (h2.and h3)), inter_subset_left,
    _,add_pos_of_nonneg_of_pos (weight_regular p h.1).1 he,fun y hy => hy.2.1.le,?_⟩
  intro I hn hi
  have hl : factor p T x - η ≤ priceOn p T I :=
    le_csInf (hn.image _) (by rintro _ ⟨y,hy,rfl⟩; exact (hi hy).2.2.1.le)
  have hq : bend T x - η ≤ curvatureFloor T I :=
    le_csInf (hn.image _) (by rintro _ ⟨y,hy,rfl⟩; exact (hi hy).2.2.2.le)
  refine ⟨lt_of_lt_of_le (sub_pos.mpr hb) hq,hw.le.trans ?_⟩
  unfold cellRate
  rw [sub_sub_cancel,show ∀ u : ℝ, 720*(u/720) = u from by intro u;ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl (pow_nonneg ha.1.le 3))
    (pow_le_pow_left₀ (sub_nonneg.mpr hb.le) hq 2) (sq_nonneg _)
    (mul_nonneg (pow_nonneg ha.1.le 3) ((sub_nonneg.mpr hf.le).trans hl))

end Wits.Gaussian.V14

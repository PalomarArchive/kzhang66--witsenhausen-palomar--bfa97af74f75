/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndResolution
public import Wits.V13MeshLattice

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}
open Knots Knots.Algo Oracle
variable {a : Plant} {q : ℕ} {x y u v l r M z : ℝ} {A B : ℝ → ℝ}
open TableBound
variable {L : ℚ} {x' y' u' v' : ℝ}

variable {k R H : ℕ}

theorem mesh_coverage (h : Matches a p) (q : ℕ) (hr : H ≤ R)
    (hx : |x| ≤ H) (hy : |y| ≤ H) (hu : |u| ≤ R) (hv : |v| ≤ R)
    (he : (localLip a R:ℝ)*(Algo.step k:ℝ) < ε) :
    let T := (output h).U q
    ∃ z ≤ count k R, trueCost p T (tick k H) (offers k R)
      (floorIndex k H x) (floorIndex k H y) z ≤ segment p T x y u v + ε := by
  intro T
  have hm : (H:ℝ) ≤ R := by exact_mod_cast hr
  obtain ⟨_,h₁,h₁'⟩ := rounded k H hx
  obtain ⟨_,h₂,h₂'⟩ := rounded k H hy
  obtain ⟨hs,h₃,h₃'⟩ := rounded k R hu
  obtain ⟨ht,h₄,h₄'⟩ := rounded k R hv
  have hg := offered k R (floorIndex k H x) (floorIndex k H y) _ _ hs ht
  refine ⟨_,hg.1,?_⟩
  rw [trueCost,hg.2]
  have hL : (R:ℝ) ≤ ((R:ℚ):ℝ) := by simp
  have hh := segment_lip h q (hx.trans (hm.trans hL)) (hy.trans (hm.trans hL))
    (hu.trans hL) (hv.trans hL) (h₁'.trans (hm.trans hL)) (h₂'.trans (hm.trans hL))
    (h₃'.trans hL) (h₄'.trans hL) h₁ h₂ h₃ h₄
  exact (sub_le_iff_le_add'.mp (by
    rw [←neg_le_neg_iff,neg_sub]
    exact (neg_le_neg he.le).trans (abs_le.mp hh).1))

end Wits.Gaussian.V13.Design.Mesh

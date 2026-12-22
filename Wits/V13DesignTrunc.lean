/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13DesignQuarter

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Design
open Spline
variable {ℓ u v d w α β q r γ : ℝ} {f h : ℝ → ℝ}

def trunc (f : ℝ → ℝ) (γ u v z : ℝ) := min ((f z-(u+v*z))^2) (γ^2)
theorem active_quarter (hl : 0 < ℓ) (hγ : 0 < γ)
    (hu : ∀ z ∈ span ℓ, |f z-f 0| ≤ γ/8)
    (hw : ∃ z ∈ span ℓ, γ ≤ |f z-(u+v*z)|) :
    7*γ/8 ≤ peak ℓ u v (f 0) ∧
    ∃ a b, Icc a b ⊆ span ℓ ∧ b-a = ℓ/4 ∧
      ∀ x ∈ Icc a b, γ^2/16 ≤ trunc f γ u v x := by
  obtain ⟨z,hz,he⟩ := hw
  have hp : 7*γ/8 ≤ peak ℓ u v (f 0) := by
    have ht := abs_sub_le (f z) (f 0) (u+v*z)
    rw [abs_sub_comm (f 0)] at ht
    have hh := peak_all hz u v (f 0)
    unfold diff at hh
    linarith only [he,ht,hu z hz,hh]
  obtain ⟨a,b,hs,hab,hh⟩ := large_quarter hl u v (f 0)
  refine ⟨hp,a,b,hs,hab,?_⟩
  intro x hx
  have ht := abs_sub_le (u+v*x) (f x) (f 0)
  rw [abs_sub_comm (u+v*x) (f x)] at ht
  have hn := hh x hx
  unfold diff at hn
  have hg : γ/4 ≤ |f x-(u+v*x)| := by linarith only [hγ,hp,ht,hn,hu x (hs hx)]
  have hm := pow_le_pow_left₀ (by positivity) hg 2
  rw [sq_abs] at hm
  exact le_min (by linarith only [hm]) (by linarith [sq_nonneg γ])
end Design

end Wits.Gaussian.V13

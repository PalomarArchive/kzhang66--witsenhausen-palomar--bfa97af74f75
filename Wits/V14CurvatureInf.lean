/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14CellTransfer

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search
variable {p : Parameters} {r s : Bits} {x u v A α : ℝ} {K : Set ℝ}
open V11
variable {q : ℕ → Bits} {U H : ℕ → ℝ → ℝ}
open V13.Design
variable {c b ε γ ℓ : ℝ} {f g T : ℝ → ℝ} {B : ℕ → ℝ → ℝ}

def curvatureFloor (T : ℝ → ℝ) (K : Set ℝ) :=
  sInf ((fun x => |deriv (deriv T) x|) '' K)

theorem sign_from_inf (hp : IsPreconnected K) (hk : K ⊆ clear T)
    (hb : 0 < curvatureFloor T K) :
    (∀ x ∈ K, curvatureFloor T K ≤ deriv (deriv T) x) ∨
    (∀ x ∈ K, deriv (deriv T) x ≤ -curvatureFloor T K) := by
  have hc : ContinuousOn (deriv (deriv T)) K := fun _ hx =>
    (hk hx).1.deriv.deriv.continuousAt.continuousWithinAt
  have h (x) (hx : x ∈ K) : curvatureFloor T K ≤ |deriv (deriv T) x| :=
    csInf_le ⟨0, by rintro _ ⟨y,_,rfl⟩;exact abs_nonneg _⟩ ⟨x,hx,rfl⟩
  by_cases hh : ∀ x ∈ K, curvatureFloor T K ≤ deriv (deriv T) x
  · exact Or.inl hh
  push_neg at hh
  obtain ⟨x,hx,h1⟩ := hh
  have hn : deriv (deriv T) x ≤ 0 := by
    rcases le_abs.mp (h x hx) with h'|h' <;> linarith
  right
  intro y hy
  rcases le_abs.mp (h y hy) with h2|h2
  · obtain ⟨z,hz,h3⟩ := hp.intermediate_value hx hy hc
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hn,hb.le.trans h2⟩)
    have h4 := h z hz
    rw [h3,abs_zero] at h4
    exact (not_le.mpr hb h4).elim
  · linarith

end Wits.Gaussian.V14

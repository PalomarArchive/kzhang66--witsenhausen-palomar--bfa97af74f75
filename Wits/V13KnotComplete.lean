/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotAssemble

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Knots
open Central Refit Stage
variable {M r v m ρ : ℝ} {s : Set ℝ} {μ : Measure ℝ}

variable {C D : Finset ℚ} {n q : ℕ} {τ : ℝ} {plan : p.Plan}

theorem slack (b a : ℝ) (ht : 0 < τ) :
    ∃ ζ : ℝ, 0 < ζ ∧ b*(a+ζ)^2+τ/2 < b*a^2+τ := by
  have hc : Continuous (fun ζ : ℝ => b*(a+ζ)^2+τ/2) := by fun_prop
  have hh : (fun ζ : ℝ => b*(a+ζ)^2+τ/2) 0 < b*a^2+τ := by simp;linarith
  exact ((show ∀ᶠ ζ in 𝓝[>] (0:ℝ), 0 < ζ from self_mem_nhdsWithin).and
    ((hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually (gt_mem_nhds hh))).exists

theorem certificate (w : plan.Output) (q : ℕ) (E : Rules C) (hn : 0 < n) (ht : 0 < τ) :
    ∃ (D : Finset ℚ) (h : C ⊆ D) (V : Tests D) (ζ : ℝ),
      D.card ≤ C.card+(n-1) ∧ 0 < ζ ∧ divides (aux p) D n ζ ∧
      budget p (size p)*(1/(n:ℝ)+ζ)^2+τ/2 < budget p (size p)/(n:ℝ)^2+τ ∧
      accepted p (w.U q) (τ/2) h E V := by
  obtain ⟨ζ,hζ,hc⟩ := slack (budget p (size p)) (1/(n:ℝ)) ht
  obtain ⟨D,h,hcard,hq,_⟩ := rational_overlay (aux p) C hn hζ
  obtain ⟨B,hb⟩ := response_exists (signal_sq (w.along.adm q))
  choose V hV using fun j => valid_exists hb (centroid_mean p (region D j))
    (half_pos ht) (E (back h j))
  refine ⟨D,h,V,ζ,hcard,hζ,hq,?_,hV⟩
  simpa only [div_pow,one_pow,mul_one_div] using hc

def target (w : plan.Output) (q n : ℕ) (τ : ℝ) :=
  upper w q-lower w q+budget p (size p)/(n:ℝ)^2+τ

theorem eq_B5 (w : plan.Output) (q : ℕ) (E : Rules C) (hn : 0 < n) (ht : 0 < τ) :
    ∃ (D : Finset ℚ) (h : C ⊆ D) (V : Tests D),
      D.card ≤ C.card+(n-1) ∧ accepted p (w.U q) (τ/2) h E V ∧
      (∀ j, 0 < (selected h E V j).1) ∧
      (∀ j, (V j).proposedHigh < (V j).low → ∀ x ∈ region D j,
        send D (selected h E V) x = send C E x) ∧
      (let T := send D (selected h E V)
       Signal p T ∧ 0 ≤ fittedCost p T-p.optimum ∧
       fittedCost p T-p.optimum ≤ Gamma w q T ∧ Gamma w q T ≤ target w q n τ) := by
  obtain ⟨D,h,V,ζ,hc,hζ,hd,hb,hk⟩ := certificate w q E hn ht
  obtain ⟨hs,he⟩ := assemble (signal_sq (w.along.adm q)) (half_pos ht) hk
  have hf := send_signal p (selected h E V)
  refine ⟨D,h,V,hc,hk,hs,fun j hj _ hx => retained h E V j hj
    (hk j) (half_pos ht) hx,hf,(projection w q hf).1,(projection w q hf).2,?_⟩
  apply le_trans (proposal_error w q (partition p D) (overlay_mass hd hn hζ) he)
  unfold target
  linarith only [hb]
end Knots

end Wits.Gaussian.V13

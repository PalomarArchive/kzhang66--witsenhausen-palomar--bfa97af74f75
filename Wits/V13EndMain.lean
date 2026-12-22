/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndEqual
public import Wits.V13EndDecay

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

def stageIndex (m : ℕ) := orderM m-1

noncomputable def designSignal (a : Plant) (m : ℕ) :=
  if h : 3 ≤ m then policy a (stageIndex m) h else fun _ => (0:ℝ)

def controller (a : Plant) (m : ℕ) :=
  if h : 3 ≤ m then atPoint a (stageIndex m) h else fun _ => (0:ℚ)

theorem read_controller (a : Plant) (m : ℕ) (t : ℚ) :
    (controller a m t:ℝ) = designSignal a m t := by
  by_cases h : 3 ≤ m
  · simp only [controller,designSignal,dif_pos h]
    exact evaluate _ _ _ _
  simp [controller,designSignal,h]

theorem design_signal (p : Parameters) (a : Plant) (m : ℕ) :
    Signal p (designSignal a m) := by
  unfold designSignal
  split
  · apply policy_ok
  exact const_ok p 0

theorem coarse_comparison (h : Matches a p) (hm : 3 ≤ m) :
    let A := (output h).U (stageIndex m)
    let V := designSignal a m
    p.optimum ≤ fittedCost p V ∧ fittedCost p V ≤ p.cost V (p.fit A) ∧
    p.cost V (p.fit A) < p.optimum + 1/(m:ℝ)^6 + flatError p m +
      tailBill p A m + 1/(m:ℝ)^6 := by
  intro A V
  let q := stageIndex m
  obtain ⟨B,hB⟩ := response_exists (p := p) (signal_sq ((output h).along.adm q))
  obtain ⟨z,hz,h₀⟩ := flat_global (M := Knots.size p) hB (Knots.moment (output h) q) (flatStep_nn m)
    (flatStep_eq hm)
  have h₁ := (selected_bound (output h) q).2.trans (tol_bound hm)
  have h₂ : z ≤ p.optimum + 1/(m:ℝ)^6 + flatError p m := by
    unfold flatError
    exact h₀.trans (add_le_add (sub_le_iff_le_add'.mp h₁) le_rfl)
  obtain ⟨_,_,hl,hr,hu⟩ := policy_bound h q hm hz
  have hv : V = policy a q hm := dif_pos hm
  rw [hv]
  exact ⟨hl,hr,hu.trans_le (add_le_add (add_le_add h₂ le_rfl) le_rfl)⟩

theorem tail_unscaled (h : Matches a p) :
    Tendsto (fun m => tailBill p ((output h).U (stageIndex m)) m) atTop (𝓝 0) := by
  have ht := stage_tails h stageIndex
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => integral_nonneg (zero_pos _ _)) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact le_mul_of_one_le_left (integral_nonneg (zero_pos _ _))
    (one_le_pow₀ (show 1 ≤ (m:ℝ) by exact_mod_cast hm))

end Wits.Gaussian.V13.Design.Mesh

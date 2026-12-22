/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoSum

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

open Cutoff Quad Grid

def stageTable (a : Plant) (q : ℕ) (f : ℚ → Raw) : Raw :=
  let m := rad a q
  readTable a m (stateCount m) (pickFirst a q m (choose a (q+1))) f

theorem ae_stage (h : Matches a p) (q : ℕ) :
    let m := rad a q
    (output h).U q =ᵐ[p.source] stateRead m (stateCount m) (pickFirst a q m (choose a (q+1))) := by
  intro m
  have he : choose a (q+1) = (output h).e.seq (q+1) := by
    have ht := ((output h).selected_prefix q).2.1
    rw [program_scores] at ht
    exact ht
  rw [he]
  exact edits (a := a) p m (gridN m) (stateCount m) _ _

theorem stageTable_valid (h : Matches a p) (q : ℕ) {f : ℝ → ℝ} {r : ℚ → Raw}
    (hf : ∀ x : ℚ, Valid (r x) (f x)) :
    Valid (stageTable a q r) (∫ x, f ((output h).U q x) ∂p.source) := by
  have hh := integral_congr_ae (μ := p.source)
    (show (fun x => f ((output h).U q x)) =ᵐ[p.source] _ from
      (ae_stage h q).fun_comp f)
  rw [hh]
  exact readTable_valid h _ _ _ hf

def gauss (y x : ℚ) := Oracle.decay (lit ((x-y)^2/2))

theorem gauss_valid (y x : ℚ) : Valid (gauss y x) (W y x) := by
  unfold gauss W
  have h := (Oracle.const_ok ((x-y)^2/2)).small (by positivity)
  push_cast at h
  rwa [neg_div]

end Wits.Gaussian.V13.Knots.Algo

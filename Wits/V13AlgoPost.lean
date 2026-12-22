/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoStage

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

def denom (a : Plant) (q : ℕ) (y : ℚ) := stageTable a q (gauss y)
def num (a : Plant) (q : ℕ) (y : ℚ) := stageTable a q fun x => prod (lit x) (gauss y x)

theorem denom_ok (h : Matches a p) (q : ℕ) (y : ℚ) :
    Valid (denom a q y) (Z (p.source.map ((output h).U q)) y) := by
  rw [Z,integral_map ((output h).along.adm q).sig.aemeasurable
    (show Measurable (W (y:ℝ)) by unfold W;fun_prop).aestronglyMeasurable]
  exact stageTable_valid h q (f := W (y:ℝ)) (gauss_valid y)

theorem num_ok (h : Matches a p) (q : ℕ) (y : ℚ) :
    Valid (num a q y) (Wits.Gaussian.M (p.source.map ((output h).U q)) y) := by
  rw [Wits.Gaussian.M,integral_map ((output h).along.adm q).sig.aemeasurable
    (show Measurable (fun x : ℝ => x * W (y:ℝ) x) by unfold W;fun_prop).aestronglyMeasurable]
  exact stageTable_valid h q (f := fun x => x*W (y:ℝ) x)
    (fun x => (Oracle.const_ok x).mul (gauss_valid y x))

theorem denom_safe (a : Plant) (q : ℕ) (y : ℚ) : safe (denom a q y) := by
  obtain ⟨p,h⟩ := represents a
  letI := (Measure.isProbabilityMeasure_map_iff (μ := p.source) ((output h).along.adm q).sig.aemeasurable).mpr inferInstance
  exact (denom_ok h q y).safe_of (Zpos _ _)

def receiver (a : Plant) (q : ℕ) (y : ℚ) : Raw :=
  Oracle.div (num a q y) (denom a q y) (denom_safe a q y)

theorem receiver_valid (h : Matches a p) (q : ℕ) (y : ℚ) :
    Valid (receiver a q y) (p.fit ((output h).U q) y) :=
  (num_ok h q y).quotient (denom_ok h q y) (denom_safe a q y)

end Wits.Gaussian.V13.Knots.Algo

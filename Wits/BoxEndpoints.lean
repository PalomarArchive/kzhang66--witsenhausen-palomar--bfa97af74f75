/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxCongruence
public import Wits.BoxBills

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 2200000
open Finset
set_option maxRecDepth 5000

theorem endpoint_499800 : tablePrice 499800 * 1000000 < 167754 * P * multiplier := by
  rw [tablePrice,cost_congr risk_map]
  decide +kernel

theorem endpoint_500200 : tablePrice 500200 * 1000000 < 167754 * P * multiplier := by
  rw [tablePrice,cost_congr risk_map]
  decide +kernel
end Wits.Gaussian.TableBound

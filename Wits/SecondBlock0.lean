/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SecondGrid

@[expose] public section
namespace Wits.Gaussian.Second
set_option maxHeartbeats 12000000
set_option maxRecDepth 4000
theorem group_000 : many 0 5 = true := by decide +kernel
theorem group_005 : many 5 5 = true := by decide +kernel
theorem group_010 : many 10 5 = true := by decide +kernel
theorem group_015 : many 15 5 = true := by decide +kernel
theorem group_020 : many 20 5 = true := by decide +kernel
theorem group_025 : many 25 5 = true := by decide +kernel
theorem group_030 : many 30 5 = true := by decide +kernel
theorem group_035 : many 35 5 = true := by decide +kernel
theorem group_040 : many 40 5 = true := by decide +kernel

end Wits.Gaussian.Second

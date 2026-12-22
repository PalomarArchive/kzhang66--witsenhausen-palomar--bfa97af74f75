/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SecondGrid

@[expose] public section
namespace Wits.Gaussian.Second
set_option maxHeartbeats 12000000
set_option maxRecDepth 4000
theorem group_090 : many 90 5 = true := by decide +kernel
theorem group_095 : many 95 5 = true := by decide +kernel
theorem group_100 : many 100 5 = true := by decide +kernel
theorem group_105 : many 105 5 = true := by decide +kernel
theorem group_110 : many 110 5 = true := by decide +kernel
theorem group_115 : many 115 5 = true := by decide +kernel
theorem group_120 : many 120 5 = true := by decide +kernel
theorem group_125 : many 125 5 = true := by decide +kernel
theorem group_130 : many 130 5 = true := by decide +kernel

end Wits.Gaussian.Second

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SecondGrid

@[expose] public section
namespace Wits.Gaussian.Second
set_option maxHeartbeats 12000000
set_option maxRecDepth 4000
theorem group_045 : many 45 5 = true := by decide +kernel
theorem group_050 : many 50 5 = true := by decide +kernel
theorem group_055 : many 55 5 = true := by decide +kernel
theorem group_060 : many 60 5 = true := by decide +kernel
theorem group_065 : many 65 5 = true := by decide +kernel
theorem group_070 : many 70 5 = true := by decide +kernel
theorem group_075 : many 75 5 = true := by decide +kernel
theorem group_080 : many 80 5 = true := by decide +kernel
theorem group_085 : many 85 5 = true := by decide +kernel

end Wits.Gaussian.Second

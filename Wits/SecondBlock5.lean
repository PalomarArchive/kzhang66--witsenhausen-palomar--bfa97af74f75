/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SecondGrid

@[expose] public section
namespace Wits.Gaussian.Second
set_option maxHeartbeats 12000000
set_option maxRecDepth 4000
theorem group_225 : many 225 5 = true := by decide +kernel
theorem group_230 : many 230 5 = true := by decide +kernel
theorem group_235 : many 235 5 = true := by decide +kernel
theorem group_240 : many 240 5 = true := by decide +kernel
theorem group_245 : many 245 5 = true := by decide +kernel
theorem group_250 : many 250 5 = true := by decide +kernel
theorem group_255 : many 255 5 = true := by decide +kernel
theorem group_260 : many 260 5 = true := by decide +kernel
theorem group_265 : many 265 5 = true := by decide +kernel

end Wits.Gaussian.Second

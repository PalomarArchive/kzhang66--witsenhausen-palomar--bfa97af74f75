/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SecondGrid

@[expose] public section
namespace Wits.Gaussian.Second
set_option maxHeartbeats 12000000
set_option maxRecDepth 4000
theorem group_180 : many 180 5 = true := by decide +kernel
theorem group_185 : many 185 5 = true := by decide +kernel
theorem group_190 : many 190 5 = true := by decide +kernel
theorem group_195 : many 195 5 = true := by decide +kernel
theorem group_200 : many 200 5 = true := by decide +kernel
theorem group_205 : many 205 5 = true := by decide +kernel
theorem group_210 : many 210 5 = true := by decide +kernel
theorem group_215 : many 215 5 = true := by decide +kernel
theorem group_220 : many 220 5 = true := by decide +kernel

end Wits.Gaussian.Second

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SecondGrid

@[expose] public section
namespace Wits.Gaussian.Second
set_option maxHeartbeats 12000000
set_option maxRecDepth 4000
theorem group_135 : many 135 5 = true := by decide +kernel
theorem group_140 : many 140 5 = true := by decide +kernel
theorem group_145 : many 145 5 = true := by decide +kernel
theorem group_150 : many 150 5 = true := by decide +kernel
theorem group_155 : many 155 5 = true := by decide +kernel
theorem group_160 : many 160 5 = true := by decide +kernel
theorem group_165 : many 165 5 = true := by decide +kernel
theorem group_170 : many 170 5 = true := by decide +kernel
theorem group_175 : many 175 5 = true := by decide +kernel

end Wits.Gaussian.Second

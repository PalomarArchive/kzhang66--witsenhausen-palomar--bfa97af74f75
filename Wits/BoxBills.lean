/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxData

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 3000000
open Finset
set_option maxRecDepth 5000
def billed (i : ℤ) : ℤ :=
  if i = (-2050206) then 699247992819548661773781 else
  if i = (-2045103) then 601198325165824219407121 else
  if i = (-2040000) then 563472984504765358256673 else
  if i = (-2034897) then 587001665980802667586769 else
  if i = (-2029794) then 672784826789821573192646 else
  if i = (-1341174) then 537282473156619153381457 else
  if i = (-1336337) then 453702347501654857207636 else
  if i = (-1331500) then 422809927611069187649921 else
  if i = (-1326663) then 445153758260577563230113 else
  if i = (-1321826) then 521327420249998204972451 else
  if i = (-665324) then 395308574162182800597525 else
  if i = (-660662) then 322552667418097601750460 else
  if i = (-656000) then 297701921678559926030355 else
  if i = (-651338) then 321011853436898861300343 else
  if i = (-646676) then 392771812330330566723405 else
  if i = (-9240) then 332879084812387863724590 else
  if i = (-4620) then 262731787186231183910138 else
  if i = (0) then 239354632857676168505312 else
  if i = (4620) then 262731787186231183910138 else
  if i = (9240) then 332879084812387863724590 else
  if i = (646676) then 392771812330330566723405 else
  if i = (651338) then 321011853436898861300343 else
  if i = (656000) then 297701921678559926030355 else
  if i = (660662) then 322552667418097601750460 else
  if i = (665324) then 395308574162182800597525 else
  if i = (1321826) then 521327420249998204972451 else
  if i = (1326663) then 445153758260577563230113 else
  if i = (1331500) then 422809927611069187649921 else
  if i = (1336337) then 453702347501654857207636 else
  if i = (1341174) then 537282473156619153381457 else
  if i = (2029794) then 672784826789821573192646 else
  if i = (2034897) then 587001665980802667586769 else
  if i = (2040000) then 563472984504765358256673 else
  if i = (2045103) then 601198325165824219407121 else
  if i = (2050206) then 699247992819548661773781 else
  0
theorem risk00 : riskBill decoder0 decoder (-2050206) = billed (-2050206) := by decide +kernel
theorem risk01 : riskBill decoder0 decoder (-2045103) = billed (-2045103) := by decide +kernel
theorem risk02 : riskBill decoder0 decoder (-2040000) = billed (-2040000) := by decide +kernel
theorem risk03 : riskBill decoder0 decoder (-2034897) = billed (-2034897) := by decide +kernel
theorem risk04 : riskBill decoder0 decoder (-2029794) = billed (-2029794) := by decide +kernel
theorem risk05 : riskBill decoder0 decoder (-1341174) = billed (-1341174) := by decide +kernel
theorem risk06 : riskBill decoder0 decoder (-1336337) = billed (-1336337) := by decide +kernel
theorem risk07 : riskBill decoder0 decoder (-1331500) = billed (-1331500) := by decide +kernel
theorem risk08 : riskBill decoder0 decoder (-1326663) = billed (-1326663) := by decide +kernel
theorem risk09 : riskBill decoder0 decoder (-1321826) = billed (-1321826) := by decide +kernel
theorem risk10 : riskBill decoder0 decoder (-665324) = billed (-665324) := by decide +kernel
theorem risk11 : riskBill decoder0 decoder (-660662) = billed (-660662) := by decide +kernel
theorem risk12 : riskBill decoder0 decoder (-656000) = billed (-656000) := by decide +kernel
theorem risk13 : riskBill decoder0 decoder (-651338) = billed (-651338) := by decide +kernel
theorem risk14 : riskBill decoder0 decoder (-646676) = billed (-646676) := by decide +kernel
theorem risk15 : riskBill decoder0 decoder (-9240) = billed (-9240) := by decide +kernel
theorem risk16 : riskBill decoder0 decoder (-4620) = billed (-4620) := by decide +kernel
theorem risk17 : riskBill decoder0 decoder (0) = billed (0) := by decide +kernel
theorem risk18 : riskBill decoder0 decoder (4620) = billed (4620) := by decide +kernel
theorem risk19 : riskBill decoder0 decoder (9240) = billed (9240) := by decide +kernel
theorem risk20 : riskBill decoder0 decoder (646676) = billed (646676) := by decide +kernel
theorem risk21 : riskBill decoder0 decoder (651338) = billed (651338) := by decide +kernel
theorem risk22 : riskBill decoder0 decoder (656000) = billed (656000) := by decide +kernel
theorem risk23 : riskBill decoder0 decoder (660662) = billed (660662) := by decide +kernel
theorem risk24 : riskBill decoder0 decoder (665324) = billed (665324) := by decide +kernel
theorem risk25 : riskBill decoder0 decoder (1321826) = billed (1321826) := by decide +kernel
theorem risk26 : riskBill decoder0 decoder (1326663) = billed (1326663) := by decide +kernel
theorem risk27 : riskBill decoder0 decoder (1331500) = billed (1331500) := by decide +kernel
theorem risk28 : riskBill decoder0 decoder (1336337) = billed (1336337) := by decide +kernel
theorem risk29 : riskBill decoder0 decoder (1341174) = billed (1341174) := by decide +kernel
theorem risk30 : riskBill decoder0 decoder (2029794) = billed (2029794) := by decide +kernel
theorem risk31 : riskBill decoder0 decoder (2034897) = billed (2034897) := by decide +kernel
theorem risk32 : riskBill decoder0 decoder (2040000) = billed (2040000) := by decide +kernel
theorem risk33 : riskBill decoder0 decoder (2045103) = billed (2045103) := by decide +kernel
theorem risk34 : riskBill decoder0 decoder (2050206) = billed (2050206) := by decide +kernel

theorem risk_map : (signals0 :: signals.map Prod.snd).map (riskBill decoder0 decoder) =
    (signals0 :: signals.map Prod.snd).map billed := by
  exact (congrArg₂ List.cons risk00 (congrArg₂ List.cons risk01 (congrArg₂ List.cons risk02 (congrArg₂ List.cons risk03 (congrArg₂ List.cons risk04 (congrArg₂ List.cons risk05 (congrArg₂ List.cons risk06 (congrArg₂ List.cons risk07 (congrArg₂ List.cons risk08 (congrArg₂ List.cons risk09 (congrArg₂ List.cons risk10 (congrArg₂ List.cons risk11 (congrArg₂ List.cons risk12 (congrArg₂ List.cons risk13 (congrArg₂ List.cons risk14 (congrArg₂ List.cons risk15 (congrArg₂ List.cons risk16 (congrArg₂ List.cons risk17 (congrArg₂ List.cons risk18 (congrArg₂ List.cons risk19 (congrArg₂ List.cons risk20 (congrArg₂ List.cons risk21 (congrArg₂ List.cons risk22 (congrArg₂ List.cons risk23 (congrArg₂ List.cons risk24 (congrArg₂ List.cons risk25 (congrArg₂ List.cons risk26 (congrArg₂ List.cons risk27 (congrArg₂ List.cons risk28 (congrArg₂ List.cons risk29 (congrArg₂ List.cons risk30 (congrArg₂ List.cons risk31 (congrArg₂ List.cons risk32 (congrArg₂ List.cons risk33 (congrArg₂ List.cons risk34 rfl)))))))))))))))))))))))))))))))))))
end Wits.Gaussian.TableBound

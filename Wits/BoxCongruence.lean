/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxPrice

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 2200000
open Finset
set_option maxRecDepth 5000

theorem cost_congr {r r' : ℤ → ℤ} {a : ℤ} {t : Steps}
    (he : (a :: t.map Prod.snd).map r = (a :: t.map Prod.snd).map r') (s : ℤ) :
    costInt s r a t = costInt s r' a t := by
  obtain ⟨h1,h2⟩ := List.cons.inj he
  have h3 : total (sourceJump s r) a t = total (sourceJump s r') a t := by
    induction t generalizing a with
    | nil => rfl
    | cons w t ih =>
      obtain ⟨c,b⟩ := w
      obtain ⟨hb,ht⟩ := List.cons.inj h2
      rw [total,total,ih (a := b) (by exact h2) hb ht]
      simp only [sourceJump,constant,h1,hb]
  rw [costInt,costInt,h3,constant,constant,h1]

end Wits.Gaussian.TableBound

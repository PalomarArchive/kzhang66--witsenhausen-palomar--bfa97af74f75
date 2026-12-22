/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Global

@[expose] public section
/- Eq. (4.9). At index n the paper's stage number is n+1. -/
open Finset
noncomputable section
namespace Wits.Gaussian.Parameters
open Search
theorem running_bounds (p : Parameters) (e : Data) (hf : e.F = p.F) (n : ℕ) :
    let s := Finset.range (n+1)
    let hn : s.Nonempty := ⟨n,Finset.mem_range.mpr (by omega)⟩
    let L := s.sup' hn (fun i => e.z i - η i/2)
    let U := s.inf' hn (fun i => e.z i + η i/2)
    L ≤ p.optimum ∧ p.optimum ≤ U ∧ U-L ≤ (1/2:ℝ)^(n+1+3) := by
  intro s hn L U
  have hm : n ∈ s := mem_range.mpr (by omega)
  have hL : e.z n - η n/2 ≤ L := le_sup' (fun i => e.z i - η i/2) hm
  have hU : U ≤ e.z n + η n/2 := inf'_le (fun i => e.z i + η i/2) hm
  refine ⟨sup'_le hn _ (fun i _ => (p.score_bounds e hf i).1),
    le_inf' hn _ (fun i _ => (p.score_bounds e hf i).2),?_⟩
  change U - L ≤ η n
  linarith
end Wits.Gaussian.Parameters

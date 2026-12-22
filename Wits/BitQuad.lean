/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitLoopInput

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}
variable {α : Type} {I : ι → Finset α} {F : ι → α → ℚ} {σ k : ℚ} {m₀ : ℕ → ℕ} {j : ι → ℤ}
variable {X : Env ι} {s r : ι → ℕ}

theorem fast_area (ha : Fast X f) (hb : Fast X g) (hn : FastN X n) :
    Fast X (fun i => area (f i) (g i) (n i)) := by
  have hs : Fast X (fun i => step (f i) (g i) (n i)) := (hb.sub ha).div hn.1
  unfold area
  apply fast_range hn
  let I := rangeOf n
  have ht := hs.lift I Nat.cast
  have hp := (ha.lift I Nat.cast).add ((range_input hn).1.mul ht)
  have hx := hn.lift I Nat.cast
  exact ht.mul (((Fast.const 1).add (((hp.power 2).div (Fast.const 2)).div hx.1)).inv.pow hx)

theorem fast_raw {u : ι → ℚ} (ha : Fast X f) (hb : Fast X g) (hu : Fast X u)
    (hf : Small X.stage f) (hg : Small X.stage g) (hh : Small X.stage u) :
    Fast X (fun i => raw (f i) (g i) (u i)) := by
  have ht := hb.sub ha
  have hl := ha.abs.add hb.abs
  have hw := (ht.mul ((hl.power 4).add (ht.mul hl))).mul (hu.power 2)
  have hd := hg.sub hf
  have hy := hf.abs.add hg.abs
  have hz := (hd.mul ((hy.pow 4).add (hd.mul hy))).mul (hh.pow 2)
  exact fast_area ha hb ((hw.ceil hz).add (FastN.const 1))

theorem fast_mass (ha : Fast X f) (hb : Fast X g) (hn : FastN X n)
    (hf : Small X.stage f) (hg : Small X.stage g) (hl : Linear X.stage n) :
    Fast X (fun i => mass (f i) (g i) (n i)) := by
  have hc : Fast X (fun i => cutoff (n i)) := (Fast.const 2).pow (hn.add (FastN.const 2))
  have hh : Small X.stage (fun i => cutoff (n i)) := (hl.plus 2).two
  exact (fast_raw ha hb hc hf hg hh).div (fast_raw hc.neg hc hc hh.neg hh hh)

end Wits.Gaussian.BitCost

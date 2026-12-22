/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitScore

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}
variable {α : Type} {I : ι → Finset α} {F : ι → α → ℚ} {σ k : ℚ} {m₀ : ℕ → ℕ} {j : ι → ℤ}
variable {X : Env ι} {s r : ι → ℕ}
variable {l N : ι → ℕ} {v : ι → ℤ → ℚ} {u : ι → ℚ}
variable {M : ℕ → ℕ}

theorem Fast.nfloor (hf : Fast X f) (hs : Small X.stage f) :
    FastN X (fun i => ⌊f i⌋₊) :=
  ⟨hf.unary .nat,hs.ceil.from_le (fun _ => Nat.floor_le_ceil _)⟩

theorem fast_decay (hm : FastN X m) (σ : ℚ) :
    Fast X (fun i => decayQ σ (m i)) := by
  have hh := ((hm.1.power 2).div (Fast.const (denomQ σ))).nfloor
    ((hm.2.small.pow 2).div (denomQ σ))
  exact (Fast.const (1/2)).pow hh

theorem fast_Bh (hm : FastN X m) (k σ : ℚ) :
    Fast X (fun i => hBudget k σ (m i)) := by
  have a := hm.1
  have z := Fast.const (X := X)
  have d := (((z 3).mul a).add (z (2*(σ+1)))).add (z 2)
  have g := (z (4*4)).add ((z 4).mul d)
  have b := (((z 4).add (d.power 2)).mul (z 2)).add ((z 2).mul d)
  exact (((z 1).add ((z (2*k^2)).mul a)).add (g.add b)).mul a

theorem fast_Br (hm : FastN X m) (σ : ℚ) :
    Fast X (fun i => rBudget σ (m i)) := by
  have a := hm.1
  have z := Fast.const (X := X)
  have b := ((FastN.const 100).mul (hm.pow 2)).1
  have d := (z 20).mul ((a.add (z (σ+1))).add (z 1))
  have r := ((z 1).add a).add (z (2*(σ+1)))
  exact ((d.mul r).mul (z (rConstant σ))).mul
    ((b.power 2).add ((z 2).mul (b.add (z 2))))

theorem fast_limit (hm : FastN X m) (k σ : ℚ) :
    Fast X (fun i => limitQ k σ (m i)) := by
  have d := fast_decay hm σ
  have hr := (fast_Br hm σ).mul d
  have hh := (fast_Bh hm k σ).mul d
  have ht := ((Fast.const (srcQ k σ)).mul d).max ((Fast.const (noiseQ σ)).mul d)
  exact hr.max (hh.max (((Fast.const 2).mul d).max ht))

end Wits.Gaussian.BitCost

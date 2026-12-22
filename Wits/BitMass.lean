/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitLocation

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

def Tab (X : Env ι) (m n : ι → ℕ) (v : ι → ℤ → ℚ) :=
  Fast (X.grid m n) (fun z => v z.1.1 z.1.2) ∧
    Small (X.grid m n).stage (fun z => v z.1.1 z.1.2)

theorem fast_precision (hq : FastN X X.stage) (hm : FastN X m) (hn : FastN X n)
    (hv : Tab X m n v) :
    let J := fun i => precisionFor (labels (m i) (n i)) (v i) (tolerance (X.stage i))
    FastN X J ∧ Linear X.stage J := by
  have hs := fast_grid (F := fun i j => |v i j|) hm hn hv.1.abs
  have he := tol_inv X.stage
  have h := (Small.sum (I := gridOf m n) (F := fun i j => |v i j|)
    (grid_cost hm.2 hn.2) hv.2.abs).mul he
  have h0 := (hs.div (tol_fast hq)).ceil (by simpa only [div_eq_mul_inv] using h)
  exact ⟨(h0.op .log).add (FastN.const 1),h0.2.log.plus 1⟩

theorem fast_weighted (hq : FastN X X.stage) (hm : FastN X m) (hn : FastN X n)
    (hv : Tab X m n v) (hu : Fast X u) (hu' : Small X.stage u) (a c : ℚ) :
    Fast X (fun i =>
      let j := precisionFor (labels (m i) (n i)) (v i) (tolerance (X.stage i))
      ∑ y ∈ labels (m i) (n i), mass (wall a (u i) (n i) y/c)
        (wall a (u i) (n i) (y+1)/c) j * v i y) := by
  obtain ⟨hJ,hJ'⟩ := fast_precision hq hm hn hv
  let I := gridOf m n
  let p := parent I
  have hy := grid_input hm hn
  have hz := label_small hm.2 hn.2
  have hx := hn.lift I Int.cast
  have hu1 := hu.lift I Int.cast
  have hu2 := hu'.restrict p
  apply fast_grid hm hn
  exact (fast_mass ((Fast.loc hy hx hu1 a).div (Fast.const c))
    ((Fast.loc hy.next hx hu1 a).div (Fast.const c))
    (hJ.lift I Int.cast) ((Small.loc hz hu2 a _).div c)
    ((Small.loc (next_small hz) hu2 a _).div c) (hJ'.restrict p)).mul hv.1

theorem fast_risk (hq : FastN X X.stage) (hm : FastN X m) (hn : FastN X n)
    (hv : Tab X m n v) (hu : Fast X u) (hu' : Small X.stage u) :
    Fast X (fun i => price (m i) (n i) (v i) (u i) (tolerance (X.stage i))) := by
  let I := gridOf m n
  have h1 := hu.lift I Int.cast
  have h2 := hu'.restrict (parent I)
  have ht : Tab X m n (fun i => difference (u i) (v i)) :=
    ⟨((h1.sub hv.1).power 2).sub (h1.power 2),((h2.sub hv.2).pow 2).sub (h2.pow 2)⟩
  simpa only [div_one,price] using
    (hu.power 2).add (fast_weighted hq hm hn ht hu hu' 1 1)

end Wits.Gaussian.BitCost

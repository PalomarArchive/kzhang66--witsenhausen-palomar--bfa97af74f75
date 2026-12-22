/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitSetup
public import Wits.BitPoly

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
namespace Setup

theorem b_exp (h : Setup X M) (σ : ℚ) (hu : ∀ i, |u i| ≤ M (X.stage i)) :
    Linear X.stage (fun i => ⌈bExp σ (u i)⌉₊) := by
  obtain ⟨C,hC⟩ := h.linear
  let R := ⌈4*(σ+1)^2+sExp σ⌉₊
  refine ⟨C+R,fun i => Nat.ceil_le.mpr ?_⟩
  have hi := pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
  rw [sq_abs] at hi
  have hr : 4*(σ+1)^2+sExp σ ≤ (R:ℚ) := Nat.le_ceil _
  have ht : (M (X.stage i):ℚ)^2 ≤ ((C*(X.stage i+1):ℕ):ℚ) := by exact_mod_cast hC _
  have hz := Nat.cast_le (α := ℚ) |>.mpr
    (Nat.le_mul_of_pos_right R (Nat.succ_pos (X.stage i)))
  rw [add_mul,Nat.cast_add,bExp]
  linarith

theorem target_ready (h : Setup X M) (hs : 0 < σ) (hy : Fast X u)
    (hu : ∀ i, |u i| ≤ M (X.stage i)) :
    let B := fun i => bExp σ (u i)
    let V := fun i => target σ (u i) (qPrecision σ (X.stage i) (M (X.stage i))/2)
    Fast X B ∧ Small X.stage B ∧ Fast X V ∧ Small X.stage (fun i => (V i)⁻¹) := by
  intro B V
  have h0 := h.radius.2.small.bound hu
  have hb : Fast X B := ((hy.power 2).add (Fast.const (4*(σ+1)^2))).add (Fast.const (sExp σ))
  have h1 : Small X.stage B :=
    ((h0.pow 2).add (Small.const (4*(σ+1)^2))).add (Small.const (sExp σ))
  have hh := hb.ceil h1
  have hf := ((Fast.const 1).div ((Fast.const 3).pow hh)).div (Fast.const 16)
  have hc := hy.abs.add (Fast.const (2*(σ+1)))
  refine ⟨hb,h1,(((h.tolerance σ).div (Fast.const 2)).mul hf).div ((Fast.const 1).add hc),?_⟩
  have hv := ((Small.const 16).mul (h.b_exp σ hu).three).mul (h.inv_error hs)
  have hz := (Small.const 1).add (h0.abs.add (Small.const (2*(σ+1))))
  simpa only [V,target,cap,floorQ,lowerExp,div_eq_mul_inv,mul_inv_rev,inv_inv,one_mul]
    using hz.mul hv

theorem fast_point (h : Setup X M) (hs : 0 < σ) (hy : Fast X u)
    (hu : ∀ i, |u i| ≤ M (X.stage i)) :
    Fast X (fun i => pointQ σ (100*M (X.stage i)^2) (X.stream i)
      (u i) (qPrecision σ (X.stage i) (M (X.stage i))/2)) := by
  obtain ⟨hb,hb',hv,hv'⟩ := h.target_ready hs hy hu
  have h1 := fast_exp (Fast.const (sExp σ)) hv (Small.const _) hv'
  have h2 := fast_exp hb hv hb' hv'
  obtain ⟨h3,h4⟩ := fast_poly h.Nfast hy
  have hd := ((h1.div (Fast.const 4)).add h3).max (h2.div (Fast.const 16))
  have hc := hy.abs.add (Fast.const (2*(σ+1)))
  exact (hc.neg.max (hc.min (h4.div hd))).add hy
end Setup

end Wits.Gaussian.BitCost

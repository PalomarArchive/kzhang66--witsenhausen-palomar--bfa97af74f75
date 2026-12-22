/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitMass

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

structure Setup (X : Env ι) (M : ℕ → ℕ) : Prop where
  stage : FastN X X.stage
  radius : FastN X (M ∘ X.stage)
  linear : ∃ C : ℕ, ∀ i, M i^2 ≤ C*(i+1)

variable {M : ℕ → ℕ}
namespace Setup

theorem lift (h : Setup X M) (I : ι → Finset α) (tag : α → ℚ) :
    Setup (X.push I tag) M :=
  ⟨h.stage.lift _ _,h.radius.lift _ _,h.linear⟩
theorem Nfast (h : Setup X M) :
    FastN X (fun i => 100*M (X.stage i)^2) := (FastN.const 100).mul (h.radius.pow 2)
theorem linearN (h : Setup X M) :
    Linear X.stage (fun i => 100*M (X.stage i)^2) := by
  obtain ⟨C,hC⟩ := h.linear
  exact ⟨100*C,fun i => cap_n hC 100 (X.stage i)⟩
theorem states (h : Setup X M) : FastN X (fun i => stateCount (M (X.stage i))) :=
  h.radius.add (h.Nfast.dyadic h.linearN)
theorem tolerance (h : Setup X M) (σ : ℚ) :
    Fast X (fun i => qPrecision σ (X.stage i) (M (X.stage i))) :=
  (tol_fast h.stage).div ((Fast.const 20).mul
    ((h.radius.1.add (Fast.const (σ+1))).add (Fast.const 1)))
theorem floor (h : Setup X M) (σ : ℚ) : Fast X (fun i => qFloor σ (M (X.stage i))) := by
  have hn := ((h.radius.1.power 2).add (Fast.const (4*(σ+1)^2))).ceil
    ((h.radius.2.small.pow 2).add (Small.const _))
  exact ((Fast.const 1).div ((Fast.const 3).pow hn)).div (Fast.const 4)

theorem envelope (h : Setup X M) (σ : ℚ) :
    Fast X (fun i => qB σ (M (X.stage i)) (100*M (X.stage i)^2)) := by
  have hn := h.Nfast
  exact (Fast.const 1).add ((((Fast.const (4*3^⌈sExp σ⌉₊)).mul hn.1).mul
    ((hn.1.add (Fast.const 1)).power 2)).mul
    ((Fast.const 2).pow ((FastN.const 5).mul (h.radius.pow 2))))
theorem lip (h : Setup X M) (σ : ℚ) :
    Fast X (fun i => qL σ (M (X.stage i)) (100*M (X.stage i)^2)) := by
  have hp := h.envelope σ
  have hm := h.radius.1
  exact (Fast.const 2).add ((hp.add ((hm.add (Fast.const (2*(σ+1)))).mul
    (hp.add ((Fast.const 2).mul hm)))).div (h.floor σ))
theorem obs (h : Setup X M) (hs : 0 < σ) :
    FastN X (fun i => obsCount σ (X.stage i) (M (X.stage i))) := by
  obtain ⟨C,hC⟩ := h.linear
  refine ⟨?_,Small.of_exp (cap_obs hC hs) X.stage⟩
  have hq := ((h.lip σ).div (h.tolerance σ)).unary Unary.ceil
  simpa only [obsCount,Nat.cast_add,Function.comp_apply] using h.radius.1.add hq

theorem inv_error (h : Setup X M) (hs : 0 < σ) :
    Small X.stage (fun i => (qPrecision σ (X.stage i) (M (X.stage i))/2)⁻¹) := by
  obtain ⟨C,hC⟩ := h.linear
  simpa only [div_eq_mul_inv,mul_inv_rev,inv_inv] using
    (Small.const 2).mul (Small.of_exp (cap_precision hC hs) X.stage)
end Setup

end Wits.Gaussian.BitCost

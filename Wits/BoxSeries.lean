/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CentralDensity
public import Wits.CellMass

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 2200000
open Finset
set_option maxRecDepth 5000
def tay (n : ℕ) (t : ℝ) := ∑ i ∈ range n, (-t)^i / i.factorial

theorem tay_d (n : ℕ) (x : ℝ) :
    HasDerivAt (tay (n+1)) (-tay n x) x := by
  have he : tay (n+1) = fun t : ℝ => (∑ i ∈ range n, (-t)^(i+1)/(i+1).factorial)+1 := by
    ext t
    simp [tay,Finset.sum_range_succ']
  have hd (i : ℕ) : HasDerivAt (fun t : ℝ => (-t)^(i+1)/(i+1).factorial)
      (-((-x)^i/i.factorial)) x := by
    convert (((hasDerivAt_id' x).fun_neg.fun_pow (i+1)).div_const ((i+1).factorial:ℝ)) using 1
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
  rw [he,tay,← Finset.sum_neg_distrib]
  exact (HasDerivAt.fun_sum (u := range n) (fun i _ => hd i)).add_const _

theorem raise_zero {f d : ℝ → ℝ} (h : ∀ x, HasDerivAt f (d x) x) (h0 : f 0 = 0)
    (hd : ∀ x ≥ 0, 0 ≤ d x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have df : Differentiable ℝ f := fun t => (h t).differentiableAt
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) df.continuous.continuousOn df.differentiableOn
    intro t ht
    rw [(h t).deriv]
    exact hd t (interior_subset ht)
  exact h0.symm.le.trans (hm (le_refl (0:ℝ)) hx hx)

theorem tay_zero (n : ℕ) : tay (n+1) 0 = 1 := by
  simp [tay,Finset.sum_range_succ']

theorem alternating (m : ℕ) : ∀ x : ℝ, 0 ≤ x →
    tay (2*m) x ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ tay (2*m+1) x := by
  induction m with
  | zero =>
    intro x hx
    simp [tay,(Real.exp_pos (-x)).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]
  | succ m ih =>
    have h1 : ∀ x : ℝ, 0 ≤ x → tay (2*(m+1)) x ≤ Real.exp (-x) := by
      intro x hx
      rw [show 2*(m+1) = 2*m+1+1 by omega]
      apply sub_nonneg.mp
      refine raise_zero (fun t => (hasDerivAt_id' t).fun_neg.exp.fun_sub (tay_d (2*m+1) t))
        (by simp [tay_zero]) (fun t ht => ?_) hx
      linarith only [(ih t ht).2]
    intro x hx
    refine ⟨h1 x hx,sub_nonneg.mp ?_⟩
    refine raise_zero (fun t => (tay_d (2*(m+1)) t).fun_sub (hasDerivAt_id' t).fun_neg.exp)
      (by simp [tay_zero]) (fun t ht => ?_) hx
    linarith only [h1 t ht]

def baseTerm (i : ℕ) (x : ℝ) := (x^2/2)^i/i.factorial
def element (cdf : Bool) (i : ℕ) (x : ℝ) :=
  if cdf then baseTerm i x * x/(2*i+1) else baseTerm i x

theorem primitive_term (i : ℕ) (x : ℝ) :
    HasDerivAt (element true i) (baseTerm i x) x := by
  have hf : element true i = fun t : ℝ => t^(2*i+1)/(2^i * i.factorial*(2*(i:ℝ)+1)) := by
    ext t
    simp only [element,if_true,baseTerm,div_pow,← pow_mul]
    rw [pow_succ t]
    field_simp
  rw [hf]
  convert (((hasDerivAt_id' x).pow (2*i+1)).div_const (2^i * i.factorial*(2*(i:ℝ)+1))) using 1
  simp only [baseTerm,div_pow,← pow_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.add_sub_cancel]
  field_simp

end Wits.Gaussian.TableBound

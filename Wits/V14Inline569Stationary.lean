/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Inline569
public import Wits.V11LinearCost

@[expose] public section
/- The same caveat as in V14Inline569, now starting on a regular analytic
   branch that is the pointwise best response to its own fitted receiver. -/
open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inline569
open Parameters V11
set_option maxHeartbeats 1000000

theorem stationary_change (p : Parameters) (hk : p.k = 1/2) (hs : p.σ = 2)
    {a : ℝ} (ha : 0 < a) :
    let T := fun x : ℝ => (1/2:ℝ)*x
    p.fit T = T ∧
    (∀ x, HasDerivAt T (1/2) x ∧ Opt (p.k^2) (R (p.fit T)) x (T x) ∧
      2*p.k^2*(T x-x)+deriv (R (p.fit T)) (T x) = 0) ∧
    ∃ S : ℝ → ℝ, Continuous S ∧ StrictMono S ∧ (∀ x, S (-x) = -S x) ∧
      (∀ x, a ≤ |x| → S x = T x) ∧
      0 < p.source (Ioo 0 (a/2)) ∧ (∀ x ∈ Ioo 0 (a/2), S x < T x) ∧
      Admissible p.source T (p.fit T) ∧ Admissible p.source S (p.fit S) ∧
      p.fit S 0 = p.fit T 0 ∧ p.fit T 0 = 0 := by
  let T := fun x : ℝ => (1/2:ℝ)*x
  have hfit : p.fit T = T := by
    unfold T
    rw [linear_posterior p (by norm_num : (0:ℝ) < 1/2),hs]
    norm_num [shrink]
  have hi : Integrable (fun x => T x^2) p.source := by
    unfold T
    simp_rw [mul_pow]
    exact p.source_moment.1.const_mul _
  have hm : StrictMono T := by
    intro x y h
    exact mul_lt_mul_of_pos_left h (by norm_num : (0:ℝ) < 1/2)
  refine ⟨hfit,?_,local_change (p := p) (T := T) ha (by unfold T;fun_prop) hm (by intro x;unfold T;ring) hi⟩
  intro x
  have hc : Opt (p.k^2) (R (p.fit T)) x (T x) := by
    intro w
    rw [hfit]
    unfold T
    rw [row,row,R_linear,R_linear,hk]
    linarith only [sq_nonneg (2*w-x)]
  have hd : Differentiable ℝ (R (p.fit T)) := by
    rw [hfit,show R T = (fun v => (1-1/2)^2*v^2+(1/2)^2) from
      funext (R_linear (1/2))]
    fun_prop
  refine ⟨?_,hc,?_⟩
  · simpa using (hasDerivAt_id' x).const_mul ((1:ℝ)/2)
  change 2*p.k^2*(T x-x)+deriv (R (p.fit T)) (T x) = 0
  linarith only [stationary hc (hd _).hasDerivAt]

end Wits.Gaussian.V14.Inline569

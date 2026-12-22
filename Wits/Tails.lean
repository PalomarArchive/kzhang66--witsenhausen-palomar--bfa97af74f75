/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Base

@[expose] public section
/- Appendix B. The finite gap argument keeps the observation log-density
   estimates, the integrated derivative inequality and the cone as inputs. -/
namespace Wits.Tail
open Finset
noncomputable section
set_option maxHeartbeats 500000
variable {d k K σ r x : ℝ}

theorem weighted_split {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (u v h : ℝ) :
    p*(u-h)^2+q*(v-h)^2 =
      p*q/(p+q)*(u-v)^2 + (p+q)*(h-(p*u+q*v)/(p+q))^2 := by
  have : 0 < p+q := by positivity
  field_simp
  ring

theorem record {g gx v : ℝ} (h : x < r) (h1 : d^2*(r^2-x^2) ≤ g-gx)
    (h2 : g-gx ≤ (r-x)*(r+x-2*v)) : v ≤ (1-d^2)/2*(r+x) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith

theorem decay (hd : 0 < d) (hub : d ≤ 0.0402) :
    let m := (1-d^2)/2
    let a := 1+d-d^2
    (a-1)^2 < d^2 ∧ d + m^2 < (a-m)^2 := by
  dsimp
  have h : 0 < d-d^2 := by nlinarith
  have hd2 := sq_pos_of_pos hd
  constructor
  · nlinarith [sq_lt_sq' (show -d < 1+d-d^2-1 by linarith) (show 1+d-d^2-1 < d by linarith)]
  · nlinarith [mul_pos hd h]

theorem range_sigma (h : 4.99 ≤ σ) : 0 < 1/σ^2 ∧ 1/σ^2 ≤ 0.0402 := by
  have hs : 0 < σ := by linarith
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

theorem constants (hd : 0 < d) (hu : d ≤ 0.0402) (hk : k ≤ 0.21) :
    let D := 1.001*d
    (d+D^2)/2 < 0.521*d ∧ 0.430 < 1/(2*((1+D)^2+2*d)) ∧
    k*D/(1-D) < 0.22*d ∧ (1+D)/(2*(1-D)) < 0.542 ∧ 1.075 < 1.125*(1-D) := by
  dsimp
  have hn : 0 < 1-1.001*d := by linarith
  refine ⟨?_,(lt_div_iff₀ (by positivity)).mpr ?_,(div_lt_iff₀ hn).mpr ?_,
      (div_lt_iff₀ (by positivity)).mpr ?_,?_⟩
  all_goals nlinarith [mul_le_mul_of_nonneg_right hk hd.le]

theorem force_gap {ι : Type} (A : Finset ι) (lo hi state : ι → ℝ)
    {u v l₀ l₁ c : ℝ} (hd : 0 < d) (hu : d ≤ 0.0402)
    (hpos : 0 < u) (huv : u ≤ v) (hrel : u ≤ 0.542*v)
    (hc : 0 ≤ c) (hc' : c ≤ 0.22*d)
    (hlog₀ : -0.521*d*u^2 < l₀) (hlog₁ : l₁ < -0.430*d*v^2)
    (hint : l₀-l₁ ≤ c/2*(v^2-u^2) + (1-c)/2 * ∑ i ∈ A, (hi i-lo i)^2)
    (hdisj : ∑ i ∈ A, (hi i^2-lo i^2) ≤ v^2-u^2)
    (hord : ∀ i ∈ A, lo i ≤ hi i)
    (hr : ∀ i ∈ A, 0 < state i)
    (hcone : ∀ i ∈ A, (1-1.001*d)*state i ≤ (lo i+hi i)/2) :
    ∃ i ∈ A, 1.075*d*state i < hi i-lo i := by
  by_contra! h
  have vg := hpos.trans_le huv
  have sq : u^2 ≤ (0.542*v)^2 := pow_le_pow_left₀ hpos.le hrel 2
  have main : (∑ i ∈ A, (hi i-lo i)^2) ≤ 1.125*d/2 * (v^2-u^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hdisj (by positivity : 0 ≤ 1.125*d/2))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi'
    have m : hi i-lo i ≤ 1.125*d*((lo i+hi i)/2) := by
      have hn : 1.075 ≤ 1.125*(1-1.001*d) := by linarith
      have hs := mul_le_mul_of_nonneg_right hn (hr i hi').le
      have hx : 1.075*state i ≤ 1.125*((lo i+hi i)/2) := by linarith [hcone i hi']
      linarith [mul_le_mul_of_nonneg_left hx hd.le, h i hi']
    linarith [mul_le_mul_of_nonneg_right m (sub_nonneg.mpr (hord i hi'))]
  have hsum : 0 ≤ ∑ i ∈ A, (hi i-lo i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstep : 0.430*d*v^2 - 0.521*d*u^2 <
      (0.11+1.125/4)*d*(v^2-u^2) := by
    have hy := mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr (pow_le_pow_left₀ hpos.le huv 2))
    linarith [mul_nonneg hc hsum]
  linarith [mul_le_mul_of_nonneg_left sq hd.le,mul_pos hd (sq_pos_of_pos vg)]

theorem classical (r : ℝ) : 1.075 * (1/5^2) * r = 0.043*r := by ring
end
end Wits.Tail

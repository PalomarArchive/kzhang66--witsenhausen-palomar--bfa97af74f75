/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineLiminf

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {C d f W e : ℝ} {I J : Set ℝ} {M : ℕ}

theorem slope_upper {E g : ℝ → ℝ}
    (h0 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, E y ≤ E x+g y*(y-x))
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → g y-g x ≤ 2*d*(y-x)) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, E y ≤ E x+g x*(y-x)+d*(y-x)^2 := by
  have hh (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) :
      (g y-g x)*(y-x) ≤ 2*d*(y-x)^2 := by
    rcases le_total x y with h|h
    · linarith only [mul_le_mul_of_nonneg_right (hd x hx y hy h) (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_right (hd y hy x hx h) (sub_nonneg.mpr h)]
  have ht (n : ℕ) : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      E y ≤ E x+g x*(y-x)+(1+(1/2:ℝ)^n)*d*(y-x)^2 := by
    induction n with
    | zero =>
      intro x hx y hy
      rw [pow_zero]
      linarith only [h0 x hx y hy,hh x hx y hy]
    | succ n ih =>
      intro x hx y hy
      let z := (x+y)/2
      have hz : z ∈ Icc a b := ⟨by unfold z; linarith [hx.1,hy.1],
        by unfold z;linarith [hx.2,hy.2]⟩
      have h := hh x hx z hz
      have h1 := ih x hx z hz
      have h2 := ih z hz y hy
      rw [pow_succ]
      unfold z at *
      linarith only [h,h1,h2]
  intro x hx y hy
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  have hs := (((hp.const_add 1).mul_const d).mul_const ((y-x)^2)).const_add (E x+g x*(y-x))
  rw [add_zero,one_mul] at hs
  exact ge_of_tendsto hs (.of_forall fun n => ht n x hx y hy)

def err (p : Parameters) (T : ℝ → ℝ) (m x : ℝ) :=
  row (p.k^2) (R (p.fit T)) x (T m) - Remote.score p T (p.fit T) x
theorem err_pair (ht : T ∈ p.canonical) (m x y : ℝ) :
    err p T m y ≤ err p T m x + 2*p.k^2*(T y-T m)*(y-x) := by
  have h := (Remote.canonical_policy ht).opt x (T y)
  unfold err Remote.score row
  unfold row at h
  linarith only [h]

theorem err_regular (ht : T ∈ p.canonical) (hc : Icc a b ⊆ clear T)
    (hd : ∀ z ∈ Icc a b, deriv T z ≤ d) (hm : m ∈ Icc a b) (hx : x ∈ Icc a b) :
    err p T m x ≤ p.k^2*d*(x-m)^2 := by
  have hs : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, y ≤ z →
      2*p.k^2*(T z-T m)-2*p.k^2*(T y-T m) ≤ 2*(p.k^2*d)*(z-y) := by
    intro y hy z hz h
    have hl := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
      (fun w hw => (hc hw).1.continuousAt.continuousWithinAt)
      (fun w hw => (hc (interior_subset hw)).1.differentiableAt.differentiableWithinAt)
      (fun w hw => hd w (interior_subset hw)) y hy z hz h
    linarith only [mul_le_mul_of_nonneg_left hl p.Kpos.le]
  have h := slope_upper (E := err p T m) (g := fun z => 2*p.k^2*(T z-T m))
    (fun y _ z _ => err_pair ht m y z) hs m hm x hx
  simpa only [show err p T m m = 0 by unfold err Remote.score;ring, sub_self,mul_zero,zero_mul,zero_add] using h

end Wits.Gaussian.Fine

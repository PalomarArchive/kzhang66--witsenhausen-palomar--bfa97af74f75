/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CellLoss
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
/- Proposition 5.4. Exact continuous integrals, arbitrary length and
   curvature. In centered coordinates subtract c*(ell^2/12)/2. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Gaussian.Spline
set_option maxHeartbeats 1400000

def res (ℓ c z : ℝ) := c/2*(z^2-ℓ^2/12)
theorem endpoint (ℓ c : ℝ) :
    res ℓ c (-ℓ/2) = c*ℓ^2/12 ∧ res ℓ c (ℓ/2) = c*ℓ^2/12 := by
  unfold res; constructor <;> ring

theorem cell_orthogonal (ℓ c A B : ℝ) :
    (∫ z in (-ℓ/2)..(ℓ/2), res ℓ c z*(A+B*z)) = 0 := by
  let f := fun z : ℝ => c/2*(A*(z^3/3-ℓ^2/12*z)+B*(z^4/4-ℓ^2/24*z^2))
  have hd (z : ℝ) : HasDerivAt f (res ℓ c z*(A+B*z)) z := by
    let h := hasDerivAt_id' z
    unfold f res
    convert ((((h.pow 3).div_const 3).sub (h.const_mul (ℓ^2/12))).const_mul A |>.add
      ((((h.pow 4).div_const 4).sub ((h.pow 2).const_mul (ℓ^2/24))).const_mul B)).const_mul (c/2) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (fun z _ => hd z)
    (by apply Continuous.intervalIntegrable;unfold res;fun_prop)]
  unfold f
  ring

theorem exact_quadratic (ℓ c A B : ℝ) :
    (∫ z in (-ℓ/2)..(ℓ/2), (res ℓ c z + (A+B*z))^2) =
      c^2*ℓ^5/720 + ℓ*A^2+ℓ^3*B^2/12 := by
  let u := A-c*ℓ^2/24
  let v := c/2
  let f := fun z : ℝ => u^2*z+u*B*z^2+(B^2+2*u*v)/3*z^3+B*v/2*z^4+v^2/5*z^5
  have hd (z : ℝ) : HasDerivAt f ((res ℓ c z + (A+B*z))^2) z := by
    let h := hasDerivAt_id' z
    unfold f
    convert (((((h.const_mul (u^2)).add ((h.pow 2).const_mul (u*B))).add
      ((h.pow 3).const_mul ((B^2+2*u*v)/3))).add
      ((h.pow 4).const_mul (B*v/2))).add ((h.pow 5).const_mul (v^2/5))) using 1
    unfold u v res
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (fun z _ => hd z)
    (by apply Continuous.intervalIntegrable;unfold res;fun_prop)]
  unfold f u v
  ring

theorem local_minimum {ℓ w : ℝ} (hl : 0 < ℓ) (hw : 0 < w) (c A B : ℝ) :
    let J := ∫ z in (-ℓ/2)..(ℓ/2), w*(res ℓ c z+(A+B*z))^2
    w*c^2*ℓ^5/720 ≤ J ∧ (J = w*c^2*ℓ^5/720 ↔ A=0 ∧ B=0) := by
  dsimp only
  rw [intervalIntegral.integral_const_mul,exact_quadratic]
  have h1 : 0 ≤ w*ℓ*A^2 := by positivity
  have h2 : 0 ≤ w*ℓ^3*B^2 := by positivity
  refine ⟨by linarith,⟨fun he => ?_,?_⟩⟩
  · have ha : w*ℓ*A^2 = 0 := by linarith
    have hb : w*ℓ^3*B^2 = 0 := by linarith
    exact ⟨by simpa [hw.ne',hl.ne'] using ha,by simpa [hw.ne',hl.ne'] using hb⟩
  · rintro ⟨rfl,rfl⟩;ring

def hat (ℓ z : ℝ) := 1/2+z/ℓ
theorem mass (ℓ : ℝ) (hl : 0 < ℓ) :
    (∫ z in (-ℓ/2)..(ℓ/2), hat ℓ z^2) = ℓ/3 ∧
    (∫ z in (-ℓ/2)..(ℓ/2), (1-hat ℓ z)^2) = ℓ/3 ∧
    (∫ z in (-ℓ/2)..(ℓ/2), hat ℓ z*(1-hat ℓ z)) = ℓ/6 := by
  have h (A B : ℝ) : (∫ z in (-ℓ/2)..(ℓ/2), (A+B*z)^2) = ℓ*A^2+ℓ^3*B^2/12 := by
    simpa [res] using exact_quadratic ℓ 0 A B
  have e (z : ℝ) : hat ℓ z = 1/2+ℓ⁻¹*z := by unfold hat;ring
  have e' (z : ℝ) : 1-hat ℓ z = 1/2+(-ℓ⁻¹)*z := by unfold hat; ring
  have h1 : (∫ z in (-ℓ/2)..(ℓ/2), hat ℓ z^2) = ℓ/3 := by
    simp_rw [e,h];field_simp;ring
  have h2 : (∫ z in (-ℓ/2)..(ℓ/2), (1-hat ℓ z)^2) = ℓ/3 := by
    simp_rw [e',h];field_simp;ring
  refine ⟨h1,h2,?_⟩
  have hi : IntervalIntegrable (fun z => hat ℓ z ^2) volume (-ℓ/2) (ℓ/2) := by
    apply Continuous.intervalIntegrable; unfold hat;fun_prop
  have hi' : IntervalIntegrable (fun z => (1-hat ℓ z)^2) volume (-ℓ/2) (ℓ/2) := by
    apply Continuous.intervalIntegrable;unfold hat;fun_prop
  have eh (z : ℝ) : hat ℓ z*(1-hat ℓ z) = (1-(hat ℓ z)^2-(1-hat ℓ z)^2)/2 := by ring
  simp_rw [eh]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
      ((intervalIntegrable_const).sub hi) hi',intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const,h1,h2,smul_eq_mul]
  ring

theorem row_dominance {ι : Type} (s : Finset ι) (A u : ι → ℝ)
    (d M c : ℝ) (i : ι) (hc : 0 < c) (hm : ∀ j ∈ s, |u j| ≤ |u i|)
    (hr : |d*u i + ∑ j ∈ s, A j*u j| ≤ M) (hd : c+(∑ j ∈ s, |A j|) ≤ d) :
    |u i| ≤ M/c := by
  have h : |∑ j ∈ s, A j*u j| ≤ (∑ j ∈ s, |A j|)*|u i| := by
    rw [Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hm j hj) (abs_nonneg _)
  have ht := abs_sub (d*u i + ∑ j ∈ s, A j*u j) (∑ j ∈ s, A j*u j)
  rw [add_sub_cancel_right,abs_mul] at ht
  rw [le_div_iff₀ hc]
  linarith [mul_le_mul_of_nonneg_right (hd.trans (le_abs_self _)) (abs_nonneg (u i))]

theorem stationarity {T R : ℝ → ℝ} {x K s q : ℝ}
    (ht : HasDerivAt T s x) (hr : HasDerivAt (deriv R) q (T x))
    (hs : ∀ᶠ z in 𝓝 x, 2*K*(T z-z)+deriv R (T z)=0) :
    (2*K+q)*s=2*K := by
  have he := (((ht.sub (hasDerivAt_id' x)).const_mul (2*K)).add (hr.comp x ht))
  have h0 : HasDerivAt (fun z => 2*K*(T z-z)+deriv R (T z)) 0 x :=
    (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hs
  linarith [he.unique h0]
end Wits.Gaussian.Spline

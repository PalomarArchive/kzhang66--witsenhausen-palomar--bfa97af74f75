/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObservePoly
public import Wits.ExpBounds

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {n N i : ℕ} {y h ε : ℝ} {v : ℕ → ℝ} {f : ℝ → ℝ}

theorem neville (hf : Poly (n+1) f) (v : ℕ → ℝ) (i : ℕ) :
    ∃ l r, Poly n l ∧ Poly n r ∧
    (∀ j, i ≤ j → j ≤ i+n → l (v j) = f (v j)) ∧
    (∀ j, i+1 ≤ j → j ≤ i+1+n → r (v j) = f (v j)) ∧
    ∀ x, (v (i+(n+1))-v i)*f x =
      (v (i+(n+1))-x)*l x+(x-v i)*r x := by
  obtain ⟨a,ha⟩ := Poly.reduce v hf
  refine ⟨_,_,ha i,ha (i+1),?_,?_,?_⟩
  · intro j hj hj'
    simp [roots_zero v (n+1) i j hj (by omega)]
  · intro j hj hj'
    simp [roots_zero v (n+1) (i+1) j hj (by omega)]
  intro x
  have he : roots v i (n+1) x = (x-v i)*roots v (i+1) n x := rfl
  rw [he,roots_end v (i+1) n,show i+1+n = i+(n+1) by omega]
  ring

theorem on_segment (hh : 0 < h) (hv : ∀ i j, v (i+j)-v i = (j:ℝ)*h)
    (hy : ∀ j ≤ N, |y-v j| ≤ (N:ℝ)*h)
    (hf : Poly n f) (hn : i+n ≤ N)
    (hs : ∀ j, i ≤ j → j ≤ i+n → |f (v j)| ≤ ε) :
    |f y| * (Nat.factorial n : ℝ) ≤ (2*N:ℝ)^n*ε := by
  induction n generalizing f i with
  | zero =>
    rw [hf.flat y (v i)]
    simpa using hs i le_rfl le_rfl
  | succ n ih =>
    obtain ⟨l,r,hl,hr,he,hg,hf'⟩ := neville hf v i
    have h1 := ih (i := i) hl (by omega) (fun j hj hk => by
      rw [he j hj hk];exact hs j hj (by omega))
    have h2 := ih (i := i+1) hr (by omega) (fun j hj hk => by
      rw [hg j hj hk];exact hs j (by omega) (by omega))
    have h3 := congrArg abs (hf' y)
    rw [hv,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((n+1:ℕ):ℝ)*h)] at h3
    have h4 := h3.le.trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_sub_comm (v (i+(n+1)))] at h4
    have h5 := h4.trans (add_le_add
      (mul_le_mul_of_nonneg_right (hy _ hn) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hy i (by omega)) (abs_nonneg _)))
    have h6 := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) (Nat.factorial n))
    apply le_of_mul_le_mul_left _ hh
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    linarith only [h6,mul_le_mul_of_nonneg_left (add_le_add h1 h2)
      (by positivity : 0 ≤ (N:ℝ)*h)]

theorem interpolate (hh : 0 < h) (hv : ∀ i j, v (i+j)-v i = (j:ℝ)*h)
    (hy : ∀ j ≤ N, |y-v j| ≤ (N:ℝ)*h) (hf : Poly N f) (h0 : 0 ≤ ε)
    (hs : ∀ j ≤ N, |f (v j)| ≤ ε) :
    |f y| ≤ (6:ℝ)^N*ε := by
  have h1 := on_segment hh hv hy hf (i := 0) (by omega) (fun j _ hj => hs j (by omega))
  have h2 := (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg N) N).trans
    (Quad.exponential_upper le_rfl)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (Nat.factorial N:ℝ))
  apply h1.trans
  rw [div_le_iff₀ (by positivity)] at h2
  rw [mul_pow,show (6:ℝ)=2*3 by norm_num,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ (2:ℝ)^N)) h0]

end Wits.Gaussian.Observe

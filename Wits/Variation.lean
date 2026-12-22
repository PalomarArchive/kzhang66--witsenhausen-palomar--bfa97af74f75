/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Smoothing

@[expose] public section
/- S7, S8, S9 and S13. Taylor estimates on the entire interpolation
   segment, and the polynomial identities behind the pair formula. -/
open Set
noncomputable section
namespace Wits.Variation
set_option maxHeartbeats 1100000

def Curvature (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f t ∧
    DifferentiableAt ℝ (deriv f) t ∧ c ≤ deriv (deriv f) t

theorem increasing {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g t) :
    MonotoneOn f (Icc 0 1) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hp t (interior_subset ht))

theorem segment {f : ℝ → ℝ} {c : ℝ} (hc : Curvature f c) :
    f 0 + deriv f 0 + c/2 ≤ f 1 := by
  have hi := increasing (f := fun t => deriv f t - c*t) (g := fun t => deriv (deriv f) t - c)
    (fun t ht => by
      simpa using! (hc t ht).2.1.hasDerivAt.sub ((hasDerivAt_id' t).const_mul c))
    (fun t ht => sub_nonneg.mpr (hc t ht).2.2)
  have h₀ := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have h₁ := right_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have hm := increasing (f := fun t => f t - deriv f 0*t - c/2*t^2)
      (g := fun t => deriv f t - deriv f 0 - c*t)
      (fun t ht => by
        convert ((hc t ht).1.hasDerivAt.sub ((hasDerivAt_id' t).const_mul (deriv f 0))).sub
          (((hasDerivAt_id' t).pow 2).const_mul (c/2)) using 1
        ring)
      (fun t ht => by
        have h := hi h₀ ht ht.1
        dsimp only at h ⊢
        linarith)
  have h := hm h₀ h₁ zero_le_one
  dsimp only at h
  linarith

theorem phase {j : ℝ → ℝ} {d s c e : ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ j (d+t*(s-d)) ∧
      DifferentiableAt ℝ (deriv j) (d+t*(s-d)) ∧ c ≤ deriv (deriv j) (d+t*(s-d)))
    (he : |deriv j d| ≤ e) :
    j d + c/2 * |s-d|^2 - e*|s-d| ≤ j s := by
  let U := fun t : ℝ => d+t*(s-d)
  have hu (t : ℝ) : HasDerivAt U (s-d) t := by
    simpa [U] using (((hasDerivAt_id' t).mul_const (s-d)).const_add d)
  have hi : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (j ∘ U) (deriv j (U t)*(s-d)) t :=
    fun t ht => (hd t ht).1.hasDerivAt.comp t (hu t)
  have h₀ := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have h₁ := right_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have hv := increasing (f := fun t => deriv j (U t)*(s-d) - c*(s-d)^2*t)
      (g := fun t => (deriv (deriv j) (U t)-c)*(s-d)^2)
      (fun t ht => by
        have h := ((hd t ht).2.1.hasDerivAt.comp t (hu t)).mul_const (s-d)
        convert h.sub ((hasDerivAt_id' t).const_mul (c*(s-d)^2)) using 1 <;> first | rfl | ring)
      (fun t ht => mul_nonneg (sub_nonneg.mpr (hd t ht).2.2) (sq_nonneg _))
  have hf := increasing
      (f := fun t => j (U t) - deriv j d*(s-d)*t - c/2*(s-d)^2*t^2)
      (g := fun t => deriv j (U t)*(s-d) - deriv j d*(s-d) - c*(s-d)^2*t)
      (fun t ht => by
        convert ((hi t ht).sub ((hasDerivAt_id' t).const_mul (deriv j d*(s-d)))).sub
          (((hasDerivAt_id' t).pow 2).const_mul (c/2*(s-d)^2)) using 1 <;> first | rfl | ring)
      (fun t ht => by
        have hl := hv h₀ ht ht.1
        dsimp only at hl ⊢
        rw [show U 0 = d by simp [U]] at hl
        linarith)
  have hx := hf h₀ h₁ zero_le_one
  dsimp only at hx
  rw [show U 0 = d by simp [U], show U 1 = s by simp [U]] at hx
  have hh := mul_le_mul_of_nonneg_right he (abs_nonneg (s-d))
  rw [← abs_mul] at hh
  rw [sq_abs]
  linarith [(abs_le.mp hh).1]

def P (a b : ℝ) := a^2*b^2+a*b-a^2-b^2
theorem pair_derivative (t₁ t₂ m v : ℝ) :
    let r := m-t₁-t₂
    let A := t₁*t₂
    let B := t₁+t₂
    2*(1+(m-t₁)*t₁)*(1+(m-t₂)*t₂) -
      (P t₁ t₂ + A*(v+(t₁-m)*(t₂-m))) =
      (2+2*A+B^2)+(2+A)*B*r+A*(r^2-1-v) := by
  dsimp [P]
  ring

theorem cyclic_determinant (y a b c i j k : ℝ) :
    (y-a)*(y-b)*(c-a)*(c-b)*(i-j)^2 +
    (y-b)*(y-c)*(a-b)*(a-c)*(j-k)^2 +
    (y-c)*(y-a)*(b-c)*(b-a)*(k-i)^2 =
    ((c-b)*(y-a)*i+(a-c)*(y-b)*j+(b-a)*(y-c)*k)^2 := by ring

theorem same_cell (t d : ℝ) (hd : |d| ≤ 0.33) :
    (t^2-0.33^2)^2-3*0.33^2-t^2 ≤ P (t+d) (t-d) := by
  have he : d^2 ≤ 0.33^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  unfold P
  linarith [mul_nonneg (sub_nonneg.mpr he)
    (show 0 ≤ 2*t^2 + 3 - 0.33^2 - d^2 by nlinarith [sq_nonneg t])]

theorem curved_fit {f m : ℝ → ℝ} {w : ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
      deriv (deriv f) t = 0.08*w^2 + deriv (deriv m) t)
    (hpair : ∀ t ∈ Icc (0:ℝ) 1, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      deriv (deriv m) t / 2 = a/4+b/12) : Curvature f (0.08*w^2) := by
  intro t ht
  obtain ⟨h1,h2,h3⟩ := hd t ht
  obtain ⟨a,b,ha,hb,h⟩ := hpair t ht
  exact ⟨h1,h2,by linarith⟩

theorem movement {F : ℝ → ℝ} {j L W C z : ℝ}
    (hv : Curvature F (0.08*W^2)) (h0 : F 0 = L) (hs : -2*z*W ≤ deriv F 0)
    (hl : j+C ≤ L) : j+C-2*z*W+0.04*W^2 ≤ F 1 := by
  linarith [segment hv]

theorem moving_gram {F : ℝ → ℝ} {J B M g V W A z dc di v₁ do' v₂ dw : ℝ}
    (hcur : Curvature F (0.08*W^2)) (hw : dw < 0.04)
    (hg : g^2 ≤ M) (hb : di*v₁^2+do'*v₂^2 ≤ B-M/(0.04-dw))
    (hl : J+B-5.6*A*V-dc*z*V ≤ F 0) (hs : -2*(A+g)*W ≤ deriv F 0) :
    J+di*v₁^2+do'*v₂^2+dw*W^2-5.6*A*V-2*A*W-dc*z*V ≤ F 1 := by
  have ht := sub_pos.mpr hw
  have hc : 2*g*W - (0.04-dw)*W^2 ≤ M/(0.04-dw) := by
    rw [le_div_iff₀ ht]
    linarith [sq_nonneg (g-(0.04-dw)*W)]
  linarith [segment hcur]
end Wits.Variation

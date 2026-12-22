/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Geometry
public import Wits.Search

@[expose] public section
open Filter Set Topology
noncomputable section
namespace Wits
namespace Uniform

def clip (a x : ℝ) := max (-a) (min a x)
variable {a z w u v l : ℝ}

theorem clip_bd (ha : 0 ≤ a) (x : ℝ) : |clip a x| ≤ a :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem unclipped (h : |z| ≤ a) : clip a z = z := by
  unfold clip
  rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem clip_upper (ha : 0 ≤ a) (hl : 0 < l) (hu : l ≤ u) (hv : l ≤ v)
    (z w : ℝ) : clip a (z/u)-clip a (w/v) ≤ (|z-w|+a * |u-v|)/l := by
  have hu' := hl.trans_le hu
  have hv' := hl.trans_le hv
  rcases le_or_gt (clip a (z/u)) (clip a (w/v)) with h|h
  · exact (sub_nonpos.mpr h).trans (by positivity)
  have h1 : clip a (z/u) ≤ z/u := by
    have hh := (abs_le.mp (clip_bd ha (w/v))).1.trans_lt h
    unfold clip at *
    have hg : -a < min a (z/u) := by simpa using hh
    rw [max_eq_right hg.le]
    exact min_le_right _ _
  have h2 : w/v ≤ clip a (w/v) := by
    have hh := h.trans_le (abs_le.mp (clip_bd ha (z/u))).2
    have hj : w/v < a := by
      by_contra! hn
      unfold clip at hh
      rw [min_eq_left hn] at hh
      exact (not_le_of_gt hh) (le_max_right _ _)
    unfold clip
    rw [min_eq_right hj.le]
    exact le_max_right _ _
  have h3 : (v-u)*clip a (w/v) ≤ a * |u-v| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,abs_sub_comm v u,mul_comm a]
    exact mul_le_mul_of_nonneg_left (clip_bd ha _) (abs_nonneg _)
  rw [le_div_iff₀ hl]
  linarith [(le_div_iff₀ hu').mp h1,(div_le_iff₀ hv').mp h2,le_abs_self (z-w),
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h.le)]

theorem clip_lipschitz (ha : 0 ≤ a) (hl : 0 < l) (hu : l ≤ u) (hv : l ≤ v)
    (z w : ℝ) : |clip a (z/u)-clip a (w/v)| ≤ (|z-w|+a * |u-v|)/l := by
  have h := clip_upper ha hl hv hu w z
  rw [abs_sub_comm w z, abs_sub_comm v u] at h
  exact abs_le.mpr ⟨by linarith,clip_upper ha hl hu hv z w⟩

theorem truncation_error (ha : 0 ≤ a) (hl : 0 < l) (hu : l ≤ u) (hv : l ≤ v)
    {E : ℝ} (h1 : |u-v| ≤ E) (h2 : |z-w| ≤ E) :
    |clip a (z/u)-clip a (w/v)| ≤ (1+a)*E/l := by
  apply (clip_lipschitz ha hl hu hv _ _).trans
  exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left h1 ha]) hl.le

theorem residual {m s ξ τ r t : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) (hτ : 0 ≤ τ)
    (hξ : ξ = τ/(20*(m+s+1))) (hr : |r| ≤ 5*m/2+2*s+1)
    (ht : |t| ≤ 5*m/2+2*s+1) (hd : |r-t| ≤ 2*ξ) :
    |r^2-t^2| + τ ≤ 2*τ := by
  have h1 : |r+t| ≤ 5*m+4*s+2 := by linarith [abs_add_le r t]
  have h2 : 2*ξ*(5*m+4*s+2) ≤ τ := by
    rw [hξ]
    have h3 : 0 < 20*(m+s+1) := by positivity
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ h3]
    nlinarith [mul_nonneg hτ hm,mul_nonneg hτ hs]
  rw [show r^2-t^2 = (r-t)*(r+t) by ring,abs_mul]
  linarith [mul_le_mul hd h1 (abs_nonneg _) (by linarith [abs_nonneg (r-t)] : 0 ≤ 2*ξ)]

theorem grid_min {ι : Type} (C f : ι → ℝ) (b g : ι) {τ M : ℝ}
    (ht : 0 ≤ τ) (err : ∀ i, |f i - C i| ≤ 4*τ) (low : ∀ i, M ≤ C i)
    (hbest : ∀ i, f b ≤ f i) (round : C g ≤ M+τ) :
    |f b - M| ≤ 5*τ ∧ C b-M ≤ 9*τ := by
  obtain ⟨l,h⟩ := abs_le.mp (err b)
  obtain ⟨l',h'⟩ := abs_le.mp (err g)
  exact ⟨abs_le.mpr ⟨by linarith [low b],by linarith [hbest g]⟩,by linarith [hbest g]⟩

theorem penalty {c d e g a m τ : ℝ} (h1 : |c-d| ≤ τ) (h2 : |d-e| ≤ 2*τ)
    (h3 : |e-g| ≤ 2*τ) (h4 : |a-m| ≤ 5*τ) :
    |(c-a)-(g-m)| ≤ 10*τ := by
  rw [abs_le] at *
  constructor <;> linarith

theorem budget {τ η F f J A m p P o r : ℝ}
    (hp : 0 ≤ τ) (hη : η = 100*τ)
    (ha : |A-m| ≤ 5*τ) (hb : |p-P| ≤ 10*τ)
    (ht : 0 ≤ r) (ht' : r ≤ τ) (ho : 0 ≤ o) (ho' : o ≤ τ)
    (hf : |f-(A+p)| ≤ τ) (hF : F = m+r+P+o)
    (hn : 0 ≤ p) (hj : J ≤ A+2*τ+τ) :
    |f-F| ≤ 18*τ ∧ J ≤ f+4*τ ∧ |f-F| ≤ η/2 ∧ J ≤ f+η/2 := by
  rw [abs_le] at ha hb hf
  have h : |f-F| ≤ 18*τ := abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨h,by linarith,by linarith,by linarith⟩

theorem certificate {lo hi Jstar J L U : ℝ} (hL : L ≤ Jstar) (hU : Jstar ≤ U)
    (hlo : lo ≤ J) (hhi : J ≤ hi) (ho : Jstar ≤ J) :
    max (lo-U) 0 ≤ J-Jstar ∧ J-Jstar ≤ hi-L :=
  ⟨max_le (by linarith) (by linarith),by linarith⟩

theorem point_lower {K x l M v τ : ℝ} {R : ℝ → ℝ} (hm : Opt K R x M)
    (hv : row K R l v ≤ row K R l M + 9*τ) :
    2*K*(x-l)*(v-M) ≤ 9*τ := by
  linarith [exchange K R l x v M,hm v]

theorem point_upper {K x u M v τ : ℝ} {R : ℝ → ℝ} (hm : Opt K R x M)
    (hv : row K R u v ≤ row K R u M + 9*τ) :
    2*K*(u-x)*(M-v) ≤ 9*τ := by
  linarith [exchange K R x u M v,hm v]

theorem local_mse {x y m A ξ : ℝ} (ha : |y| ≤ 2*ξ + A^2 * |x|) (hx : |x| ≤ m) :
    y^2 ≤ 8*ξ^2 + 2*A^4*(m * |x|) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h
  have g := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (abs_nonneg x)) (show 0 ≤ A^4 by positivity)
  nlinarith [sq_nonneg (2*ξ-A^2 * |x|)]

theorem stage_bits : 100*(617:ℕ)^2 = 38068900 ∧ 2*(38068900:ℕ)^2 = 2898482294420000 := by norm_num
end Uniform
end Wits

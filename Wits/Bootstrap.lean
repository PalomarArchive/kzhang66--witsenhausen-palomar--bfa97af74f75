/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Central

@[expose] public section
/- S12. Radius and ordered uses of the two-sided exterior bounds.
   No fixed point assumption is made. -/
noncomputable section
namespace Wits.Fine
set_option maxHeartbeats 1000000
def rad (B : ℝ) := 5.1e-13+Real.sqrt ((4.32162-2*B)*1e-23/0.019)
def size (V W : ℝ) := Real.sqrt (V^2+W^2)
theorem triangle (x y u v A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : x^2+y^2 ≤ A^2) (hu : u^2+v^2 ≤ B^2) :
    size (x+u) (y+v) ≤ A+B := by
  have hh : (x*u+y*v)^2 ≤ (A*B)^2 := by
    rw [mul_pow]
    exact (show (x*u+y*v)^2 ≤ (x^2+y^2)*(u^2+v^2) by
      linarith [sq_nonneg (x*v-y*u)]).trans (mul_le_mul hx hu (by positivity) (by positivity))
  have h := le_of_sq_le_sq hh (by positivity)
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by linarith⟩

theorem radius {I D J V W B : ℝ}
    (hc : I-4.32162e-23+0.019*((V-a/0.038)^2+(W-b/0.038)^2) < D)
    (hi : J ≤ I) (he : 2*B*1e-23 ≤ J-D) : size V W ≤ rad B := by
  have ht : 0 ≤ (4.32162-2*B)*1e-23/0.019 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith [sq_nonneg (V-a/0.038),sq_nonneg (W-b/0.038)]
  have hu : (V-a/0.038)^2+(W-b/0.038)^2 ≤
      Real.sqrt ((4.32162-2*B)*1e-23/0.019)^2 := by
    rw [Real.sq_sqrt ht,le_div_iff₀ (by norm_num)]
    linarith
  simpa only [add_sub_cancel] using!
    triangle _ _ _ _ _ _ (by norm_num : (0:ℝ) ≤ 5.1e-13) (Real.sqrt_nonneg _)
      shift_size.le hu

def Step (V W J D B : ℝ) (n : ℕ) :=
  size V W ≤ rad B → 2*(n:ℝ)*1e-33 ≤ J-D
structure Exterior (V W J D : ℝ) : Prop where
  start : D ≤ J
  one : Step V W J D 0 21503250588
  two : Step V W J D 2.1503250588 21557988283
  three : Step V W J D 2.1557988283 21559030540

theorem three_passes {I D J V W : ℝ}
    (hc : I-4.32162e-23+0.019*((V-a/0.038)^2+(W-b/0.038)^2) < D)
    (hi : J ≤ I) (he : Exterior V W J D) :
    2*2.1559030540e-23 ≤ J-D ∧ size V W ≤ rad 2.1559030540 := by
  have h1 := he.one (radius hc hi (by linarith [he.start]))
  have h2 := he.two (radius hc hi (by norm_num at h1; linarith))
  have h3 := he.three (radius hc hi (by norm_num at h2; linarith))
  norm_num at h3
  exact ⟨by linarith,radius hc hi (by linarith)⟩

theorem final_rad : rad 2.1559030540 < 2.79e-12 := by
  unfold rad
  rw [add_comm,← lt_sub_iff_add_lt,Real.sqrt_lt]
  all_goals norm_num

theorem phase_size {I D J j t V W : ℝ} (hi : J ≤ I)
    (hc : j+central t V W ≤ D) (hr : I-j < 4.32112013e-23)
    (he : 2*2.15590e-23 ≤ J-D) : t < 1.02e-9 := by
  have h := coarse_shift t V W
  have ha : (a^2+b^2)/0.076 < 4.859e-27 := by norm_num [a,b,η,ζ]
  by_contra! ht
  linarith [sq_nonneg (V-a/0.038),sq_nonneg (W-b/0.038),sq_nonneg (t-1.02e-9)]

theorem bootstrap {I D J j t V W : ℝ} (hi : J ≤ I)
    (hc : j+central t V W ≤ D) (hr : I-j < 4.32112013e-23)
    (he : Exterior V W J D) :
    I-J < 9.813892e-26 ∧ 2*2.1559030540e-23 ≤ J-D ∧
      size V W < 2.79e-12 ∧ t < 1.02e-9 := by
  have h := central_debit hc hr
  obtain ⟨h1,h2⟩ := three_passes h hi he
  refine ⟨?_,h1,h2.trans_lt final_rad,phase_size hi hc hr (by linarith)⟩
  linarith [sq_nonneg (V-a/0.038),sq_nonneg (W-b/0.038)]

theorem sharper_cost {I D J j : ℝ} (hr : I-j < 4.32112013e-23)
    (he : 2*2.1559030540e-23 ≤ J-D) (hc : j-2.782e-27 ≤ D) :
    I-J < 9.592222e-26 := by linarith

end Wits.Fine

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PolynomialReceiver

@[expose] public section
/- Observation table construction, bounds on the first two derivatives
   and a common Lipschitz constant on [-m,m]. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Cutoff
open Search Uniform
set_option maxHeartbeats 900000

def B (σ : ℝ) (m N : ℕ) := 1+scale σ*N*((N:ℝ)+1)^2*2^(5*m^2)
def meshL (σ : ℝ) (m N : ℕ) :=
  2+(B σ m N+((m:ℝ)+2*(σ+1))*(B σ m N+2*m))/floorP σ m

theorem sum_bound {m : ℕ} (hm : 0 < m) (σ : ℝ) (N : ℕ) (r : Bits)
    (z : ℕ → ℝ) (h0 : |z 0| ≤ 1)
    (hz : ∀ i : ℕ, i ≤ N → |z i| ≤ ((N:ℝ)+1)^2*(m:ℝ)^i) :
    |∑ i ∈ Finset.range (N+1), terms σ (kept N r) i*z i| ≤ B σ m N := by
  have hc := scale_pos σ
  have hh (j) (hj : j ∈ Finset.range N) :
      |terms σ (kept N r) (j+1)*z (j+1)| ≤ scale σ*((N:ℝ)+1)^2*2^(5*m^2) := by
    have hw := weight_pos (Nat.succ_pos j)
    have ht := cap_bound σ (kept N r) (j+1)
    rw [caps,if_neg (Nat.succ_ne_zero _)] at ht
    rw [abs_mul]
    refine (mul_le_mul ht (hz _ (Finset.mem_range.mp hj)) (abs_nonneg _) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (majorant hm (Nat.succ_pos j)).le
      (show 0 ≤ scale σ*((N:ℝ)+1)^2 by positivity)]
  rw [Finset.sum_range_succ',terms,one_mul]
  apply (abs_add_le _ _).trans
  have he := Finset.sum_le_sum hh
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  unfold B
  linarith only [h0,(Finset.abs_sum_le_sum_abs _ _).trans he]

theorem poly_bounds {m : ℕ} (hm : 0 < m) (σ : ℝ) (N : ℕ) (r : Bits)
    {y : ℝ} (hy : |y| ≤ m) :
    |poly σ N r y| ≤ B σ m N ∧ |dpoly σ N r y| ≤ B σ m N ∧
    |ddpoly σ N r y| ≤ B σ m N := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hj (i j : ℕ) (h : j ≤ i) : |y|^j ≤ (m:ℝ)^i :=
    (pow_le_pow_left₀ (abs_nonneg _) hy _).trans (pow_le_pow_right₀ h1 h)
  have hp : (1:ℝ) ≤ (N:ℝ)+1 := by simp
  have hb : (N:ℝ)+1 ≤ ((N:ℝ)+1)^2 := by nlinarith
  refine ⟨sum_bound hm σ N r (fun i => y^i) (by simp) ?_,
    sum_bound hm σ N r (fun i => (i:ℝ)*y^(i-1)) (by simp) ?_,
    sum_bound hm σ N r (fun i => (i:ℝ)*(((i-1:ℕ):ℝ)*y^(i-1-1))) (by simp) ?_⟩
  · intro i _
    rw [abs_pow]
    exact (hj i i le_rfl).trans (le_mul_of_one_le_left (by positivity) (hp.trans hb))
  · intro i hi
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_pow]
    exact mul_le_mul ((show (i:ℝ) ≤ N by exact_mod_cast hi).trans (by linarith))
      (hj i _ (by omega)) (by positivity) (by positivity)
  intro i hi
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _),abs_pow,
      ← mul_assoc,sq]
  have ha : (i:ℝ) ≤ (N:ℝ)+1 := (Nat.cast_le.mpr hi).trans (by linarith)
  have he : ((i-1:ℕ):ℝ) ≤ (i:ℝ) := by exact_mod_cast Nat.sub_le i 1
  exact mul_le_mul (mul_le_mul ha (he.trans ha) (by positivity) (by positivity))
    (hj i _ (by omega)) (by positivity) (by positivity)

theorem mv {m L : ℝ} {f g : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (g y) y)
    (hb : ∀ y, |y| ≤ m → |g y| ≤ L) {y z : ℝ} (hy : |y| ≤ m) (hz : |z| ≤ m) :
    |f y-f z| ≤ L * |y-z| := by
  simp only [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := g)
    (fun x _ => (hf x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hb x (abs_le.mpr hx))
    (convex_Icc (-m) m) (abs_le.mp hz) (abs_le.mp hy)

theorem floor_lip {m y z : ℝ} (σ : ℝ) (hy : |y| ≤ m) (hz : |z| ≤ m) :
    |floorP σ y-floorP σ z| ≤ (2*m)*|y-z| := by
  have hd (x : ℝ) : HasDerivAt (floorP σ) (floorP σ x * (-(2*x))) x := by
    have he := (((((hasDerivAt_id' x).pow 2).neg).sub_const (4*(σ+1)^2)).exp).const_mul (1/4:ℝ)
    simpa only [floorP,Nat.reduceSub,pow_one,mul_one,mul_assoc,Nat.cast_ofNat] using! he
  apply mv hd _ hy hz
  intro x hx
  have hl : floorP σ x ≤ 1 := by
    unfold floorP
    linarith [Real.exp_le_one_iff.mpr (show -x^2-4*(σ+1)^2 ≤ 0 by nlinarith [sq_nonneg (σ+1)])]
  rw [abs_mul,abs_of_pos (floor_pos _ _),abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_of_le_one_left (by positivity) hl).trans (by linarith)

theorem approx_lip {m : ℕ} (hm : 0 < m) {σ : ℝ} (hs : 0 < σ) (N : ℕ) (r : Bits)
    {y z : ℝ} (hy : |y| ≤ m) (hz : |z| ≤ m) :
    |approx σ N r y-approx σ N r z| ≤ meshL σ m N*|y-z| := by
  let D (t : ℝ) := max (poly σ N r t) (floorP σ t)
  let A (t : ℝ) := |t|+2*(σ+1)
  let u (t : ℝ) := dpoly σ N r t / D t
  have hB : 0 ≤ B σ m N := by have := scale_pos σ;unfold B;positivity
  have hp := mv (fun x => (derivative_pair σ N r x).1)
    (fun _ h => (poly_bounds hm σ N r h).2.1) hy hz
  have hd := mv (fun x => (derivative_pair σ N r x).2)
    (fun _ h => (poly_bounds hm σ N r h).2.2) hy hz
  have hu : |D y-D z| ≤ (B σ m N+2*m)*|y-z| := by
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    rw [add_mul]
    exact max_le (hp.trans (le_add_of_nonneg_right (by positivity)))
      ((floor_lip σ hy hz).trans (le_add_of_nonneg_left (by positivity)))
  have hc : |clip (A y) (u y)-clip (A y) (u z)| ≤
      ((B σ m N+((m:ℝ)+2*(σ+1))*(B σ m N+2*m))/floorP σ m)*|y-z| := by
    have hv : 0 ≤ A y := by unfold A;positivity
    apply (clip_lipschitz hv (floor_pos σ m)
      ((floor_le σ hy).trans (le_max_right (poly σ N r y) _))
      ((floor_le σ hz).trans (le_max_right (poly σ N r z) _)) _ _).trans
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (floor_pos _ _).le
    rw [add_mul (B σ m N),mul_assoc ((m:ℝ)+_)]
    exact add_le_add hd (mul_le_mul (add_le_add hy le_rfl) hu (abs_nonneg _) (by positivity))
  have ha : |A y-A z| ≤ |y-z| := by
    unfold A
    rw [add_sub_add_right_eq_sub]
    exact abs_sub_le_iff.mpr ⟨abs_sub_abs_le_abs_sub _ _,
      (abs_sub_abs_le_abs_sub _ _).trans_eq (abs_sub_comm _ _)⟩
  have hr : |clip (A y) (u z)-clip (A z) (u z)| ≤ |y-z| := by
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    exact max_le (by rw [neg_sub_neg,abs_sub_comm];exact ha)
      ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ha (by simp)))
  change |y+clip (A y) (u y)-(z+clip (A z) (u z))| ≤ _
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  unfold meshL
  linarith only [((abs_sub_le _ (clip (A y) (u z)) _).trans (add_le_add hc hr) :
    |clip (A y) (u y)-clip (A z) (u z)| ≤ _)]
end Wits.Gaussian.Cutoff

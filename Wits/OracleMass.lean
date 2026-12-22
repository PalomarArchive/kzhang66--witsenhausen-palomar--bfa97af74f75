/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OracleRaw

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Oracle
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

noncomputable def prim (x : ℝ) := unitFactor*(∫ z in (0:ℝ)..x, shape z)
theorem prim_diff {x y : ℝ} (h : x ≤ y) :
    prim y-prim x = noise.real (Ico x y) := by
  rw [prim,prim,mass_shape h,sub_eq_iff_eq_add,← mul_add,add_comm
    (∫ z in x..y, shape z),intervalIntegral.integral_add_adjacent_intervals
      (shape_cont.intervalIntegrable _ _) (shape_cont.intervalIntegrable _ _)]

theorem prim_one {x y : ℝ} (h : x ≤ y) : prim y-prim x ≤ y-x := by
  rw [prim_diff h,mass_shape h]
  have hh : (∫ z in x..y, shape z) ≤ ∫ _z in x..y, (1:ℝ) := by
    apply intervalIntegral.integral_mono_on h (shape_cont.intervalIntegrable _ _) intervalIntegrable_const
    exact fun z _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hh
  exact (mul_le_mul_of_nonneg_left hh norm_pos.le).trans (mul_le_of_le_one_left (sub_nonneg.mpr h) norm_one)

theorem prim_lip (x y : ℝ) : |prim x-prim y| ≤ |x-y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg
      (show 0 ≤ prim x-prim y by rw [prim_diff h];exact measureReal_nonneg)]
    exact prim_one h
  rw [abs_sub_comm x y,abs_sub_comm (prim x) (prim y),abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (show 0 ≤ prim y-prim x by rw [prim_diff h];exact measureReal_nonneg)]
  exact prim_one h

def cdfQ (x : ℚ) (n : ℕ) := if 0 ≤ x then mass 0 x n else -mass x 0 n

theorem prim_read (x : ℚ) (n : ℕ) : |(cdfQ x n:ℝ)-prim x| ≤ (1/2:ℝ)^n := by
  have hz : prim (↑(0:ℚ):ℝ) = 0 := by simp [prim]
  unfold cdfQ
  split
  next h =>
    have he := mass_correct h n
    rw [←prim_diff (by exact_mod_cast h),hz,sub_zero] at he
    exact he
  next h =>
    have ht := (not_le.mp h).le
    have he := mass_correct ht n
    rw [←prim_diff (by exact_mod_cast ht),hz,zero_sub] at he
    rw [Rat.cast_neg,←abs_neg,neg_sub,sub_neg_eq_add,add_comm]
    simpa only [sub_neg_eq_add] using he

def cdf (a : Raw) : Raw := fun ε => cdfQ (a (ε/2)) (depth (ε/2))
theorem Valid.cdf_ok {a : Raw} {x : ℝ} (h : Valid a x) : Valid (cdf a) (prim x) := by
  constructor
  intro ε he
  apply (abs_sub_le _ (prim (a (ε/2))) _).trans
  apply (add_le_add ((prim_read _ _).trans (deep (half_pos he)))
    ((prim_lip _ _).trans (h.ok (half_pos he)))).trans
  push_cast;linarith

def unitMass (a : Plant) (l u : ℚ) :=
  plus (cdf (div (lit u) a.s a.hs)) (neg (cdf (div (lit l) a.s a.hs)))

theorem actual_mass {a : Plant} {p : Parameters} (h : Matches a p) {l u : ℚ} (hl : l ≤ u) :
    Valid (unitMass a l u) (p.source.real (Ico (l:ℝ) (u:ℝ))) := by
  have hh : (l:ℝ) ≤ u := by exact_mod_cast hl
  rw [scale_cell p hh,←prim_diff (div_le_div_of_nonneg_right hh p.hs.le),sub_eq_add_neg]
  exact ((const_ok _).quotient h.s a.hs).cdf_ok.add ((const_ok _).quotient h.s a.hs).cdf_ok.negated

def mean (a : Plant) (m n : ℕ) (v : ℤ → ℚ) (ε : ℚ) :=
  let δ := (1/2:ℚ)^(precisionFor (labels m n) v ε)
  ∑ i ∈ labels m n, unitMass a (wall 8 0 n i) (wall 8 0 n (i+1)) δ*v i

theorem mean_ok {a : Plant} {p : Parameters} (h : Matches a p) (m n : ℕ) (v : ℤ → ℚ)
    {ε : ℚ} (he : 0 < ε) :
    |(mean a m n v ε:ℝ) - ∫ x, stateRead m n v x ∂p.source| ≤ ε := by
  rw [signal_integral]
  apply sum_error _ v _ _ he
  intro i _
  have hm := (actual_mass h (walls (by norm_num : (0:ℚ) < 8) 0 n i)).ok
    (by positivity : 0 < (1/2:ℚ)^(precisionFor (labels m n) v ε))
  rw [Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hm
  exact hm

end Wits.Gaussian.Oracle

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionUniform

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open TableBound
variable {N i : ℕ} {x : ℝ}
def band (N i : ℕ) := {x : ℝ | (i:ℝ) ≤ N*F x ∧ N*F x ≤ (i:ℝ)+1}
theorem inside (h : x ∈ cell N i) : x ∈ band N i :=
  ⟨le_of_not_gt h.2,(show (N:ℝ)*F x < i+1 by simpa only [Nat.cast_add,Nat.cast_one] using
    (show (N:ℝ)*F x < (↑(i+1:ℕ):ℝ) from h.1)).le⟩
def mark (N i : ℕ) := max (i:ℝ) (min (i+1:ℝ) (N/2:ℝ))
theorem mark_exists (hi : i < N) : ∃ z, (N:ℝ)*F z = mark N i := by
  have hn := Nat.zero_lt_of_lt hi
  have hp : (0:ℝ) < N := by positivity
  have h0 : 0 < mark N i := lt_max_of_lt_right
    (lt_min (by positivity) (by positivity))
  have h1 : mark N i < (N:ℝ) := max_lt (by exact_mod_cast hi)
    (min_lt_of_right_lt (by linarith))
  obtain ⟨z,hz⟩ := F_surj (div_pos h0 hp) ((div_lt_iff₀ hp).mpr (by linarith))
  exact ⟨z,by rw [hz,mul_div_cancel₀ _ hp.ne']⟩
def anchor (N i : ℕ) := if hi : i < N then (mark_exists hi).choose else 0
theorem marked (hi : i < N) : (N:ℝ)*F (anchor N i) = mark N i := by
  rw [anchor,dif_pos hi];exact (mark_exists hi).choose_spec
theorem anchored (hi : i < N) : anchor N i ∈ band N i := by
  simp only [band,mem_setOf_eq,marked hi,mark]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
theorem anchor_side (hi : i < N) (hx : x ∈ band N i) :
    (0 ≤ anchor N i ∧ anchor N i ≤ x) ∨ (x ≤ anchor N i ∧ anchor N i ≤ 0) := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hi
  have he (x y : ℝ) : x ≤ y ↔ (N:ℝ)*F x ≤ N*F y :=
    F_strict.le_iff_le.symm.trans ⟨fun h => mul_le_mul_of_nonneg_left h hn.le,fun h => le_of_mul_le_mul_left h hn⟩
  simp only [he 0 (anchor N i),he (anchor N i) x,he x (anchor N i),he (anchor N i) 0,
    F_zero,marked hi,mark]
  rcases le_total ((N:ℝ)/2) ((N:ℝ)*F x) with h|h
  · left
    exact ⟨le_max_of_le_right (le_min (by linarith [hx.2]) (by linarith)),
      max_le hx.1 (min_le_of_right_le h)⟩
  right
  exact ⟨le_max_of_le_right (le_min hx.2 h),max_le (by linarith [hx.1])
    (min_le_of_right_le (by linarith))⟩

theorem anchor_order {j : ℕ} (h : i ≤ j) (hj : j < N) : anchor N i ≤ anchor N j := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hj
  apply F_strict.le_iff_le.mp
  apply le_of_mul_le_mul_left _ hn
  rw [marked (h.trans_lt hj),marked hj]
  unfold mark;gcongr
theorem left_price {x y : ℝ} (h : x ≤ y) (v : ℝ)
    (hb : ∀ t ∈ Icc x y, |t| ≤ |v|) : (y-x)*bell v ≤ F y-F x := by
  rw [probabilities h,noise,Quad.cell_integral one_ne_zero h]
  have hc : Continuous bell := by unfold bell gaussianPDFReal;fun_prop
  have hh : (∫ _ in x..y, bell v) ≤ ∫ t in x..y, bell t := by
    apply intervalIntegral.integral_mono_on h intervalIntegrable_const (hc.intervalIntegrable _ _)
    intro t ht
    rw [bell_eq,bell_eq]
    apply mul_le_mul_of_nonneg_left _ norm_pos.le
    have he := pow_le_pow_left₀ (abs_nonneg t) (hb t ht) 2
    rw [sq_abs,sq_abs] at he
    unfold Quad.shape;rw [Real.exp_le_exp];linarith
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  exact hh
theorem distance (hi : i < N) (hx : x ∈ cell N i) :
    |x-anchor N i| *bell x ≤ |F x - F (anchor N i)| := by
  rcases anchor_side hi (inside hx) with ⟨h0,ha⟩|⟨ha,h0⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonneg (sub_nonneg.mpr (F_strict.monotone ha))]
    apply left_price ha
    exact fun t ht => by rw [abs_of_nonneg (h0.trans ht.1),abs_of_nonneg (h0.trans ha)];exact ht.2
  rw [abs_sub_comm,abs_sub_comm (F x),abs_of_nonneg (sub_nonneg.mpr ha),
    abs_of_nonneg (sub_nonneg.mpr (F_strict.monotone ha))]
  apply left_price ha
  exact fun t ht => by rw [abs_of_nonpos (ht.2.trans h0),abs_of_nonpos (ha.trans h0)]
                       exact neg_le_neg ht.1

end Wits.Gaussian.Resolution

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PenaltyEstimate

@[expose] public section
/- Appendix C, L1075–1081. The omitted indices have two sources:
   row number past N, or squared input beyond m²/64. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Cutoff
open Search
set_option maxHeartbeats 800000
def mass (j : ℕ) := (1/2:ℝ)^(j+1)
def remote (m : ℕ) := (1/2:ℝ)^⌈((m:ℝ)/8)^2⌉₊

theorem remote_le (m : ℕ) :
    remote m ≤ (2:ℝ)^(-(m:ℝ)^2/64) := by
  unfold remote
  rw [one_div_pow,one_div,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [Nat.le_ceil (((m:ℝ)/8)^2)]

theorem mass_sum : HasSum mass 1 := by
  convert (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_right (1/2) using 1
  · funext i; rw [mass, pow_succ]
  · norm_num

theorem weights (t : Tests) (j : ℕ) : t.weight j = mass j*(1/2:ℝ)^⌈(t.x j)^2⌉₊ := by
  rw [Tests.weight,pow_add,mass]
theorem weight_cap (t : Tests) (j : ℕ) : t.weight j ≤ mass j := by
  rw [weights]
  exact mul_le_of_le_one_right (by unfold mass;positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem beyond (t : Tests) (r : Bits) (N : ℕ) :
    |∑' j : ℕ, t.charge r (j+N)| ≤ (1/2:ℝ)^N := by
  rw [abs_of_nonneg (tsum_nonneg (fun _ => t.charge_nonneg _ _))]
  have hs := mass_sum.mul_right ((1/2:ℝ)^N)
  have hh (j) : t.charge r (j+N) ≤ mass j*(1/2:ℝ)^N := by
    refine ((mul_le_of_le_one_right (t.weight_pos _).le (min_le_left _ _)).trans
      (weight_cap t (j+N))).trans_eq ?_
    rw [mass,mass,show j+N+1 = j+1+N by omega,pow_add]
  have hg := (summable_nat_add_iff N).mpr (t.charge_sum r)
  exact (hg.tsum_le_tsum hh hs.summable).trans_eq (by simpa using hs.tsum_eq)

theorem penalty_error (t : Tests) (r : Bits) (m N : ℕ) {τ : ℝ} (ht : 0 < τ)
    (hc : (1/2:ℝ)^N+remote m ≤ τ) {a : ℕ → ℝ}
    (hi : ∀ j < N, |t.x j| ≤ (m:ℝ)/8 → |a j-min 1 (t.gap (profile r) j (t.V r j))| ≤ 10*τ)
    (ho : ∀ j < N, (m:ℝ)/8 < |t.x j| → a j = 0) :
    |(∑ j ∈ Finset.range N, t.weight j*a j) - ∑' j, t.charge r j| ≤ 11*τ := by
  have hl : 0 ≤ remote m := by unfold remote; positivity
  have he (j) (hj : j ∈ Finset.range N) :
      |t.weight j*a j - t.charge r j| ≤ mass j*(10*τ+remote m) := by
    have hj' := Finset.mem_range.mp hj
    have h0 : 0 ≤ mass j := by unfold mass; positivity
    have h1 := (t.weight_pos j).le
    rcases le_or_gt |t.x j| ((m:ℝ)/8) with h|h
    · rw [Tests.charge,← mul_sub,abs_mul,abs_of_nonneg h1]
      exact mul_le_mul (weight_cap t j) ((hi j hj' h).trans (le_add_of_nonneg_right hl))
        (abs_nonneg _) h0
    rw [ho j hj' h,mul_zero,zero_sub,abs_neg,abs_of_nonneg (t.charge_nonneg _ _)]
    have hq : ⌈((m:ℝ)/8)^2⌉₊ ≤ ⌈(t.x j)^2⌉₊ :=
      Nat.ceil_mono ((pow_le_pow_left₀ (by positivity) h.le 2).trans_eq (sq_abs (t.x j)))
    refine (mul_le_of_le_one_right h1 (min_le_left _ _)).trans ?_
    rw [weights]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) hq).trans (le_add_of_nonneg_left (by positivity))) h0
  have hg := mass_sum.mul_right (10*τ+remote m)
  have hb := hg.summable.sum_le_tsum (Finset.range N) fun i _ =>
    mul_nonneg (by unfold mass;positivity) (by positivity)
  have hh := (Finset.sum_le_sum he).trans (hb.trans_eq hg.tsum_eq)
  rw [← (t.charge_sum r).sum_add_tsum_nat_add N,← sub_sub,← Finset.sum_sub_distrib]
  apply (abs_sub _ _).trans
  exact (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans hh) (beyond t r N)).trans (by linarith)
end Wits.Gaussian.Cutoff

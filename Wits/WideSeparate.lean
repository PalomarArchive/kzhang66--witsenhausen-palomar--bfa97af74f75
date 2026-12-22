/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideGap

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 3000000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}

theorem strong_tail :
    ∀ᶠ a : ℝ in atTop, 4*K a*a^6 < TableBound.Q (spacing a*a/2) := by
  have hh := tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)
  filter_upwards [eventually_ge_atTop (1:ℝ), (hh.const_mul_atTop norm_pos).eventually
    (eventually_gt_atTop (20:ℝ)),spacing_limit.eventually (le_mem_nhds (by norm_num : (2:ℝ) < 4)),
    (small_log.comp hh).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 2/9))] with a ha he hd hg
  have hp : 0 < a := by linarith
  have ht : 20 < unitFactor*a^2 := he
  have hc := Real.log_nonneg (one_le_pow₀ (n := 2) ha)
  have hu : spacing a ≤ 4 := sub_le_self _ (by positivity)
  let b := spacing a*a/2
  have hb : 1 ≤ b := by unfold b; nlinarith
  have hb' : b ≤ 2*a := by unfold b; nlinarith
  have hk : 0 < K a := Real.exp_pos _
  have h0 : 0 ≤ b := by linarith
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 5*a^2)
  calc
    _ < unitFactor*K a*a^10 := by
      linarith only [mul_lt_mul_of_pos_right ht (by positivity : 0 < K a*a^8)]
    _ ≤ bell b := pdf_lower ha hg
    _ ≤ b*bell b := le_mul_of_one_le_left (gaussianPDFReal_nonneg _ _ _) hb
    _ ≤ (1+b^2)*TableBound.Q b := mills_lower b
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      nlinarith [pow_le_pow_left₀ h0 hb' 2]) (Q_nn b)

def precise (a : ℝ) (h : ℝ → ℝ) (v : ℝ) := riskFinite h v ∧ R h v ≤ 2*K a*a^4

theorem separation : ∀ᶠ a : ℝ in atTop, ∀ h : ℝ → ℝ, Measurable h →
    ∀ u v : ℝ, precise a h u → precise a h v →
      |u-v| < 1/a ∨ spacing a*a < |u-v| := by
  filter_upwards [strong_tail,eventually_gt_atTop (0:ℝ)] with a ha hp
  intro h hh u v hu hv
  apply Wits.Broad.separate (by positivity) (Q_nn (spacing a*a/2)) hu.2 hv.2 (overlap hh hu.1 hv.1)
  · apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ a^2)
    rw [mul_assoc _ (TableBound.Q _) _,mul_comm (TableBound.Q _),one_div,inv_pow,
      inv_mul_cancel_left₀ (by positivity : a^2 ≠ 0)]
    linarith only [ha]
  intro ht
  exact measureReal_mono (Ici_subset_Ici.mpr (by linarith : |u-v|/2 ≤ spacing a*a/2))
end Wits.Gaussian.Wide

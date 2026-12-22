/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.JointRefit

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
namespace Family
open Branch
variable {ι : Type} [Fintype ι] [Nonempty ι] {p : Parameters} {T : ℝ → ℝ} (G : Family ι p T)

theorem joint_limit : Tendsto (fun n : ℕ => (n:ℝ)^4*(reduced p (G.join n)-reduced p T))
    atTop (𝓝 G.total) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)^4*(p.cost (G.join n) (p.fit T)-reduced p T))
      atTop (𝓝 G.total) := by
    simp_rw [G.joined_cost,Finset.mul_sum]
    exact tendsto_finsetSum _ (fun i _ => G.scaled i)
  obtain ⟨C,_,hc⟩ := G.order6
  have h0 := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop C
  have he : Tendsto (fun n : ℕ => (n:ℝ)^4*G.benefit n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    · filter_upwards [hc] with n hn
      exact mul_nonneg (by positivity) hn.1
    filter_upwards [hc,eventually_gt_atTop (0:ℕ)] with n hn hn'
    apply (mul_le_mul_of_nonneg_left hn.2 (by positivity : 0 ≤ (n:ℝ)^4)).trans_eq
    simp only [Function.comp_apply]
    field_simp
  have h := hh.sub he
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with n
  unfold benefit
  ring
end Family
end Wits.Gaussian.Spline

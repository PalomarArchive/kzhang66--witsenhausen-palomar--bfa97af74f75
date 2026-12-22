/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpLower

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

open Observe
theorem exterior_mass (N : ℕ) {f : ℝ → ℝ} {C : ℝ} (hi : Integrable f) (hc : 0 ≤ C)
    (hs : ∀ n : ℕ, ∃ g : ℝ → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x : ℝ, n ≤ |x| → |x| < (n:ℝ)+1 → f x ≤ g x) ∧
      (∫ x, g x) ≤ C * (1/2:ℝ)^n) :
    (∫ x, f x) ≤ (∫ x in zone N, f x)+2*C*(1/2:ℝ)^N := by
  let F := fun n => (zone n).indicator f
  have hm (n : ℕ) : MeasurableSet (zone n) := measurableSet_lt (continuous_id.abs.measurable) measurable_const
  have hf (n : ℕ) : Integrable (F n) := hi.indicator (hm n)
  have he (n : ℕ) (hn : N ≤ n) : (∫ x, F n x) ≤ (∫ x, F N x) + 2*C*((1/2:ℝ)^N-(1/2:ℝ)^n) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      obtain ⟨g,hg,hn,hp,hl⟩ := hs n
      have hstep (x : ℝ) : F (n+1) x ≤ F n x + g x := by
        by_cases hx : |x| < n
        · have hx' : |x| < (n:ℝ)+1 := by linarith
          simp [F,zone,hx,hx',hn x,Nat.cast_add]
        by_cases hx' : |x| < (n:ℝ)+1
        · simpa [F,zone,hx,hx'] using hp x (le_of_not_gt hx) hx'
        simp [F,zone,hx,hx',hn x]
      apply (integral_mono (hf (n+1)) ((hf n).add hg) hstep).trans
      simp only [Pi.add_apply,integral_add (hf n) hg,pow_succ]
      linarith
  have hd : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ x, f x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
      (.of_forall fun n => (hf n).aestronglyMeasurable) _ hi.norm
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |x|)] with n hn
      exact (indicator_of_mem (show x ∈ zone n from hn) f).symm
    filter_upwards with n
    exact .of_forall fun x => norm_indicator_le_norm_self _ _
  apply le_of_tendsto hd
  filter_upwards [eventually_ge_atTop N] with n hn
  apply (he n hn).trans
  rw [show (∫ x, F N x) = ∫ x in zone N, f x from integral_indicator (hm N)]
  linarith [show 0 ≤ C*(1/2:ℝ)^n from by positivity]

end Wits.Gaussian.Sharp

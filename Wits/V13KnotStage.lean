/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotB1
public import Wits.V11ProposedLaw

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Knots
open Central Refit Stage
variable {M r v m ρ : ℝ} {s : Set ℝ} {μ : Measure ℝ}

variable {plan : p.Plan} (w : plan.Output)
def size (p : Parameters) := 2*p.σ+1/p.k

theorem moment (n : ℕ) :
    Real.sqrt (∫ x, w.U n x^2 ∂p.source) ≤ size p := by
  have ht : p.optimum ≤ p.k^2*p.σ^2 := (cost_lower p.Kpos p.zero_policy.1).trans_eq p.zero_policy.2
  have he : p.k^2*(∫ x, (w.U n x-x)^2 ∂p.source) ≤ p.cost (w.U n) (w.d n) :=
    le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨hu,hb⟩ := stage_upper w n
  have hl := (stage_lower w).1 n
  have hh : (1/2:ℝ)^(n+1) ≤ 1/2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have h := w.along.adm n
  have hm := (signal_moment p.source_moment.1 h).2.2
  rw [p.source_moment.2,integral_map h.sig.aemeasurable
    (show Measurable (fun v : ℝ => v^2) by fun_prop).aestronglyMeasurable] at hm
  have hk := p.hk
  have hs := p.hs
  have hid : p.k^2*(size p)^2 = (2*p.k*p.σ+1)^2 := by unfold size;field_simp
  refine Real.sqrt_le_iff.mpr ⟨by unfold size;positivity,le_of_mul_le_mul_left ?_ p.Kpos⟩
  rw [hid]
  linarith only [he,ht,hu,hb,hl,hh,mul_le_mul_of_nonneg_left hm p.Kpos.le,mul_pos hk hs]

theorem ceiling (n : ℕ) : Knots.L p (w.U n) ≤ upper w n := by
  obtain ⟨B,hb,hc,hd⟩ := best_response (signal_sq (w.along.adm n))
  have h : Response p (w.U n) B := ⟨signal_sq (w.along.adm n),signal_sq hc,hb⟩
  rw [lower_eq h]
  exact hd.trans ((refit p.source_moment.1 (w.along.adm n) _).trans (stage_upper w n).1)

theorem projection (n : ℕ) (ht : Signal p T) :
    0 ≤ fittedCost p T-p.optimum ∧ fittedCost p T-p.optimum ≤ Gamma w n T := by
  have hl : p.optimum ≤ fittedCost p T := cost_lower p.Kpos (fit_ok ht)
  have hr := refit p.source_moment.1 (fitted_cross ht (signal_sq (w.along.adm n))) (p.k^2)
  exact ⟨sub_nonneg.mpr hl,sub_le_sub hr ((stage_lower w).1 n)⟩

theorem proposal_error (n : ℕ) {ι : Type} [Fintype ι] (G : Partition p ι)
    (hd : ∀ i, (aux p).source.real (G.cell i) ≤ ρ)
    (ha : p.cost T (refitted w n) ≤ table G (w.U n) + r) :
    Gamma w n T ≤ upper w n-lower w n+budget p (size p)*ρ^2+r := by
  have hb := (bound_B1 G (signal_sq (w.along.adm n)) (moment w n) hd).1
  unfold Gamma
  linarith only [hb,ha,ceiling w n]
end Knots

end Wits.Gaussian.V13

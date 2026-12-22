/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14OuterMass

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Central Fine Function V13.Inverse V13.Refit
variable {p : Parameters} {a b l t v x y q ε c d z r w N : ℝ} {S T P : ℝ → ℝ}
variable {n i j m : ℕ} {C D : Finset ℝ}

theorem allowance_le (p : Parameters) (hr : 1 ≤ r) :
    allowance p r ≤ gate p (2*p.σ)*r^2 := by
  have hq := (mul_pos zero_lt_two p.hs).le
  have hu := jumpConstant_pos p hq
  have hc := V13.Knots.cap_pos p hq
  have h0 : r ≤ r^2 := by nlinarith
  have h1 : (1+r)^2 ≤ 4*r^2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hu.le
  have h3 := mul_le_mul_of_nonneg_left (hr.trans h0) hc.le
  unfold allowance gate
  linarith only [h0,h2,h3,hr,mul_nonneg hu.le (sq_nonneg r),mul_nonneg hc.le (sq_nonneg r)]

theorem allowance_small (p : Parameters) (hz : 0 < z) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, allowance p (cutoff m) ≤ ((m:ℝ)/z)*ε := by
  have hL : Tendsto (fun m => cutoff m ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp cutoff_top
  filter_upwards [cutoff_top.eventually (eventually_ge_atTop 1),
    hL.eventually (eventually_ge_atTop (gate p (2*p.σ)*z/ε))] with m hm hh
  refine (allowance_le p hm).trans ?_
  have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hh) (sq_nonneg (cutoff m))
  rw [← cutoff_pow m,div_mul_eq_mul_div,le_div_iff₀ hz]
  linarith only [hu]

theorem outer_panels (ht : T ∈ p.canonical) (hz : 0 < z) (he : 0 < ε)
    (hab : a < b) (ha : ∀ x, edgeMass p T x a < ε) (hb : ∀ x, edgeMass p T b x < ε) :
    ∀ᶠ m : ℕ in atTop,
      -cutoff m < a ∧ b < cutoff m ∧
      panelAt p T (-cutoff m) a (720*ε) ((m:ℝ)/z) ∧
      panelAt p T b (cutoff m) (720*ε) ((m:ℝ)/z) := by
  have h0 : 0 < 720*ε-ε := by linarith
  filter_upwards [cutoff_top.eventually (eventually_gt_atTop (-a)),
    cutoff_top.eventually (eventually_gt_atTop b),allowance_small p hz h0,
    (scale_top hz).eventually (eventually_gt_atTop 0)] with m h1 h2 h3 h4
  have h5 : -cutoff m < a := by linarith only [h1]
  have h6 : ε ≤ 720*ε/720 := by linarith
  exact ⟨h5,h2,rough_panel ht h5 (Icc_subset_Icc le_rfl (hab.trans h2).le)
    (ha _).le h4 h6 h3,rough_panel ht h2
    (Icc_subset_Icc (h5.trans hab).le le_rfl) (hb _).le h4 h6 h3⟩

end Wits.Gaussian.V14

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotExtra
public import Wits.V13C2Rows

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Inverse
open Central Refit Knots
variable {u v d w f₀ q r : ℝ} {f : ℝ → ℝ}

def coord (p : Parameters) (A : ℝ → ℝ) (v : ℝ) :=
  v + deriv (R (p.fit A)) v/(2*p.k^2)

theorem smooth (h : Response p A B) : ∀ v, AnalyticAt ℝ (R (p.fit A)) v := by
  letI : IsProbabilityMeasure (p.source.map A) := (Measure.isProbabilityMeasure_map_iff h.input.1.aemeasurable).mpr inferInstance
  exact risk_analytic (post_cont _) (Real.sqrt_nonneg _)
    (post_growth (signal_moment p.source_moment.1 (fit_ok h.input)).2.1)

theorem analytic (h : Response p A B) (v : ℝ) : AnalyticAt ℝ (coord p A) v := by
  change AnalyticAt ℝ (fun w => w + deriv (R (p.fit A)) w/(2*p.k^2)) v
  simp only [div_eq_mul_inv]
  exact analyticAt_id.add ((smooth h v).deriv.mul analyticAt_const)

theorem coord_eq (h : Response p A B) (x : ℝ) : coord p A (B x) = x := by
  have ht := Wits.stationary (h.opt x) (smooth h (B x)).differentiableAt.hasDerivAt
  have hp := p.hk
  unfold coord
  field_simp
  linarith only [ht]

theorem on_piece (h : Response p A B) (hv : v ∈ closure (range B)) :
    coord p A v = state p B v ∧ defect p A v = 0 := by
  have hh : IsClosed {v | coord p A v = state p B v ∧ defect p A v = 0} :=
    (isClosed_eq (continuous_iff_continuousAt.mpr (fun w => (analytic h w).continuousAt))
      h.state_cont).inter (isClosed_eq h.defect_cont continuous_const)
  apply closure_minimal _ hh hv
  rintro _ ⟨x,rfl⟩
  exact ⟨(coord_eq h x).trans (h.state_at x).symm,by rw [defect,h.contact_at,sub_self]⟩

theorem row_deriv (h : Response p A B) (x v : ℝ) :
    HasDerivAt (row (p.k^2) (R (p.fit A)) x) (2*p.k^2*(coord p A v-x)) v := by
  convert (((hasDerivAt_id' v).sub_const x).pow 2).const_mul (p.k^2)
    |>.add (smooth h v).differentiableAt.hasDerivAt using 1
  · rfl
  simp only [coord,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have := p.hk
  field_simp
  ring
end Inverse

end Wits.Gaussian.V13

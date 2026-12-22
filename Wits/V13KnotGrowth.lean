/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13LossTerms
public import Wits.StageEnvelope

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

def cap (p : Parameters) (M : ℝ) := (2+M)*(1+1/p.k)
def basic (p : Parameters) := 3*p.σ*Real.sqrt (2*Real.pi)
def budget (p : Parameters) (M : ℝ) :=
  p.k^2*basic p*(4*p.σ*Real.sqrt (3*Real.pi/2)+2*cap p M)
def decay (p : Parameters) (x : ℝ) := Real.exp (-x^2/(6*p.σ^2))
def aux (p : Parameters) : Parameters :=
  {p with σ := Real.sqrt 3*p.σ, hs := by have := p.hs;positivity}
def spread (p : Parameters) : Parameters :=
  {p with σ := 2*Real.sqrt 3*p.σ, hs := by have := p.hs;positivity}
theorem cap_pos (p : Parameters) (hm : 0 ≤ M) : 0 < cap p M := by
  have := p.hk
  unfold cap
  positivity
theorem basic_pos (p : Parameters) : 0 < basic p := by
  have := p.hs
  unfold basic
  positivity
theorem budget_pos (p : Parameters) (hm : 0 ≤ M) : 0 < budget p M := by
  have := p.hs
  have := p.hk
  have := cap_pos p hm
  have := basic_pos p
  unfold budget
  positivity

theorem row_cap (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ M) (x : ℝ) :
    |B x| ≤ 2*|x|+cap p M := by
  have hn := (Real.sqrt_nonneg _).trans hm
  have hk := p.hk
  letI : IsProbabilityMeasure (p.source.map A) := (Measure.isProbabilityMeasure_map_iff h.input.1.aemeasurable).mpr inferInstance
  have hg (y : ℝ) : |p.fit A y| ≤ 2*|y|+M := by
    have ht := post_growth (signal_moment p.source_moment.1 (fit_ok h.input)).2.1 y
    rw [integral_map h.input.1.aemeasurable
      (show Measurable (fun v : ℝ => v^2) by fun_prop).aestronglyMeasurable] at ht
    exact ht.trans (by gcongr)
  have hz := R_zero hn hg
  have hh : 2+M ≤ p.k*cap p M := by
    unfold cap
    field_simp
    nlinarith [mul_nonneg hk.le hn]
  have hu := pow_le_pow_left₀ (by positivity : 0 ≤ 2+M) hh 2
  apply Wits.growth p.Kpos (R_nn _ _) (cap_pos p hn).le
  apply (h.opt x 0).trans
  rw [row,zero_sub,neg_sq]
  linarith

theorem state_cap (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ M) (v : ℝ) :
    |v| ≤ 2*|state p B v|+cap p M := by
  have hr := Real.sqrt_nonneg (∫ x, A x^2 ∂p.source)
  have hc := cap_pos p (hr.trans hm)
  refine abs_le.mpr ⟨?_,?_⟩
  · by_contra! hbad
    let x := (v+cap p M)/4 - |state p B v|/2
    have hx : x < state p B v := by unfold x;linarith [neg_abs_le (state p B v)]
    have hn : x < 0 := by unfold x;linarith [abs_nonneg (state p B v)]
    have hb := (abs_le.mp (row_cap h hm x)).1
    rw [abs_of_neg hn] at hb
    have ht := h.below hx
    unfold x at ht hb
    linarith
  by_contra! hbad
  let x := (v-cap p M)/4 + |state p B v|/2
  have hx : state p B v < x := by unfold x;linarith [le_abs_self (state p B v)]
  have hn : 0 < x := by unfold x;linarith [abs_nonneg (state p B v)]
  have hb := (abs_le.mp (row_cap h hm x)).2
  rw [abs_of_pos hn] at hb
  have ht := h.above hx
  unfold x at ht hb
  linarith
end Knots

end Wits.Gaussian.V13

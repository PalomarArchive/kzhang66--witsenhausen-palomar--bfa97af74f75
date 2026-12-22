/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotApprox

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

def expense (p : Parameters) (A : ℝ → ℝ) (s : Set ℝ) (d : ℚ × ℚ) :=
  ∫ x in s, bill p A x (line d x) ∂p.source

theorem expense_limit (h : Response p A B) (s : Set ℝ) (v : ℝ) :
    Tendsto (fun n => expense p A s (angle v n)) atTop
      (𝓝 (∫ x in s, bill p A x v ∂p.source)) := by
  letI : IsProbabilityMeasure (p.source.map A) := (Measure.isProbabilityMeasure_map_iff h.input.1.aemeasurable).mpr inferInstance
  let b := Real.sqrt (∫ y, y^2 ∂p.source.map A)
  have hg : ∀ y, |p.fit A y| ≤ 2*|y|+b :=
    post_growth (signal_moment p.source_moment.1 (fit_ok h.input)).2.1
  have hi : Integrable (roof p v b) p.source :=
    ((p.source_moment.1.add (integrable_const _)).const_mul _).add
      ((p.source_moment.1.const_mul _).add (integrable_const _))
  have hj (n : ℕ) : IntegrableOn (fun x => bill p A x (line (angle v n) x)) s p.source :=
    (row_int (fitted_cross (line_ok p (angle v n)) h.input) (p.k^2)).integrableOn
  apply tendsto_integral_of_dominated_convergence (roof p v b)
    (fun n => (hj n).aestronglyMeasurable) hi.integrableOn
    (fun n => .of_forall fun x => angle_roof hg v x n)
  filter_upwards with x
  have hc : Continuous (bill p A x) := by
    have ht := h.smooth
    unfold bill row
    fun_prop
  exact (hc.tendsto v).comp (angle_limit v x)

theorem near_affine (h : Response p A B) (hm : mean p s m) (hr : 0 < r)
    (hp : 0 < p.source.real s) :
    ∃ d : ℚ × ℚ, 0 < d.1 ∧ expense p A s d < Hcell p A s m + p.source.real s*r := by
  rw [(best_constant h hm).1]
  obtain ⟨n,hn⟩ := ((expense_limit h s (B m)).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ (mul_pos hp hr)))).exists
  exact ⟨_,angle_pos (B m) n,hn⟩

theorem positive_line (h : Response p A B) (hm : mean p s m) (hr : 0 < r) :
    ∃ d : ℚ × ℚ, 0 < d.1 ∧ expense p A s d ≤ Hcell p A s m + p.source.real s*r := by
  rcases (measureReal_nonneg (μ := p.source) (s := s)).eq_or_lt with h0|h0
  · have hz : p.source s = 0 := ((ENNReal.toReal_eq_zero_iff _).mp h0.symm).resolve_right (measure_ne_top _ _)
    refine ⟨(1,0),by norm_num,?_⟩
    rw [expense,(best_constant h hm).1,Measure.restrict_eq_zero.mpr hz,integral_zero_measure,
      integral_zero_measure,←h0,zero_mul,add_zero]
  obtain ⟨d,hd,hu⟩ := near_affine h hm hr h0
  exact ⟨d,hd,hu.le⟩

theorem nonpositive_line (h : Response p A B) (hm : mean p s m) (d : ℚ × ℚ) (hd : d.1 ≤ 0) :
    Hcell p A s m ≤ expense p A s d := by
  have hj := (row_int (fitted_cross (line_ok p d) h.input) (p.k^2)).integrableOn (s := s)
  have hi := (row_int (fitted_cross (const_ok p (B m)) h.input) (p.k^2)).integrableOn (s := s)
  let c := 2*p.k^2*(B m-line d m)
  have ht : IntegrableOn (fun x => x-m) s p.source := ((id_int p).sub (integrable_const m)).integrableOn
  have hh : (∫ x in s, bill p A x (B m)+c*(x-m) ∂p.source) ≤ expense p A s d := by
    apply integral_mono (hi.add (ht.const_mul c)) hj
    intro x
    have hx := h.opt m (line d x)
    have he := mul_nonpos_of_nonpos_of_nonneg (Rat.cast_nonpos.mpr hd : (d.1:ℝ) ≤ 0)
      (mul_nonneg p.Kpos.le (sq_nonneg (x-m)))
    dsimp only [Pi.add_apply,c]
    unfold row line at hx ⊢
    linarith only [hx,he]
  unfold bill at hh
  rw [integral_add hi (ht.const_mul c),integral_const_mul,mean_sub hm,sub_self,mul_zero,mul_zero,
    add_zero] at hh
  rw [(best_constant h hm).1]
  exact hh
end Knots

end Wits.Gaussian.V13

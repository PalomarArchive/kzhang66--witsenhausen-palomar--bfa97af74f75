/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionOuter
public import Wits.OracleMass

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open TableBound
def F (x : ℝ) := 1-TableBound.Q x
theorem probabilities {x y : ℝ} (h : x ≤ y) : F y-F x = noise.real (Ico x y) := by
  have he : noise.real (Ico x y)+noise.real (Ici y) = noise.real (Ici x) := by
    rw [← measureReal_union (μ := noise) (s₁ := Ico x y) (s₂ := Ici y)
      (disjoint_left.mpr fun _ h h' => not_le.mpr h.2 h') measurableSet_Ici,
      Set.Ico_union_Ici_eq_Ici h]
  unfold F TableBound.Q
  linarith

theorem F_zero : F 0 = 1/2 := by unfold F;rw [Q_zero];norm_num
theorem F_flip (x : ℝ) : F (-x) = TableBound.Q x := by unfold F;rw [Q_neg];ring
theorem F_deriv (x : ℝ) : HasDerivAt F (bell x) x := by
  have he : F = fun y => F 0 + Oracle.prim y-Oracle.prim 0 := by
    ext y
    rcases le_total 0 y with h|h
    · linarith only [probabilities h,Oracle.prim_diff h]
    linarith only [probabilities h,Oracle.prim_diff h]
  have e : HasDerivAt Oracle.prim (bell x) x := by
    rw [bell_eq];exact (primitive Quad.shape_cont 0 x).const_mul unitFactor
  rw [he]
  exact (e.const_add _).sub_const _

theorem F_strict : StrictMono F :=
  strictMono_of_deriv_pos (fun x => by rw [(F_deriv x).deriv];exact bell_pos x)

theorem F_range (x : ℝ) : 0 < F x ∧ F x < 1 := by
  have hn (t : ℝ) : 0 ≤ F t := by rw [← neg_neg t,F_flip];exact Q_nn _
  exact ⟨(hn _).trans_lt (F_strict (sub_one_lt x)),
    (F_strict (lt_add_one x)).trans_le (sub_le_self _ (Q_nn _))⟩

theorem F_surj {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : ∃ x, F x = q := by
  have ht : Tendsto (fun x : ℝ => Real.exp (-(x^2/2))*(1/2)) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh).mul_const (1/2:ℝ)
  obtain ⟨t,hp,hq⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (ht.eventually_lt_const (show 0 < min q (1-q) by exact lt_min h0 (by linarith)))).exists
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (F_deriv x).continuousAt
  have hv : q ∈ Icc (F (-t)) (F t) := by
    rw [F_flip,F]
    have he := lt_min_iff.mp ((tail_half hp).trans_lt hq)
    constructor <;> linarith
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by linarith : -t ≤ t) hc.continuousOn hv
  exact ⟨x,hx⟩

end Wits.Gaussian.Resolution

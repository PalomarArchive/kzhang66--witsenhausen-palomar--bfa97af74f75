/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StagePair

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Stage
open Parameters TableBound Transfer Wide
set_option maxHeartbeats 1050000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}
variable {c s l o α ρ β R₀ : ℝ}
open Real (exp log arctan)

theorem channel_int (hd : 0 < d) (t u : ℝ) :
    Integrable (err (channel d t) u) noise := by
  have hm : Measurable (err (channel d t) u) :=
    (measurable_const.sub ((channel_meas d t).comp (measurable_const.add measurable_id))).pow_const 2
  apply (((noise_int 2).const_mul 2).fun_add (integrable_const (2*d^2))).mono' hm.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,err,abs_of_nonneg (sq_nonneg _)]
  exact channel_bound hd _ _ _

theorem channel_tail (hd : 0 < d) (t u z : ℝ) (hz : z ∉ Ico (-d) d) :
    err (channel d t) u z ≤ over d z := by
  have h := channel_bound hd t u z
  unfold err over outside
  rcases lt_or_ge z (-d) with hn|hn
  · rw [indicator_of_mem (show -z ∈ Ici d by exact (by linarith : d ≤ -z)),
      indicator_of_notMem (show z ∉ Ici d by exact not_le.mpr (by linarith : z < d))]
    nlinarith
  have hz' : d ≤ z := le_of_not_gt fun hh => hz ⟨hn,hh⟩
  rw [indicator_of_mem (show z ∈ Ici d from hz'),
      indicator_of_notMem (show -z ∉ Ici d by exact not_le.mpr (by linarith : -z < d))]
  nlinarith

theorem channel_cost (hd : 0 < d) (t x : ℝ) :
    R (channel d t) (lattice d t x) ≤ d*bell (d/2)*Real.pi + decodeLoss d := by
  let u := lattice d t x
  let f := err (channel d t) u
  have hi := channel_int hd t u
  have hh := over_int d
  change (∫ z, f z ∂noise) ≤ _
  rw [← integral_add_compl (s := Ico (-d) d) measurableSet_Ico hi]
  apply add_le_add
  · rw [← Ico_union_Ico_eq_Ico (neg_nonpos.mpr hd.le) hd.le,
      setIntegral_union (disjoint_left.mpr (fun _ (hx : _ ∈ Ico (-d) 0) (hy : _ ∈ Ico 0 d) => not_lt.mpr hy.1 hx.2))
        measurableSet_Ico hi.integrableOn hi.integrableOn,add_comm]
    exact (pair_cost hd t x).trans_le (clash_high hd)
  apply (setIntegral_mono_on hi.integrableOn hh.1.integrableOn measurableSet_Ico.compl
    (fun z hz => channel_tail hd t u z hz)).trans
  apply (setIntegral_le_integral hh.1 _).trans_eq hh.2
  filter_upwards with z
  change 0 ≤ over d z
  have h (y : ℝ) : 0 ≤ outside d y := indicator_nonneg (fun _ _ => sq_nonneg _) _
  exact mul_nonneg (by norm_num) (add_nonneg (h _) (h _))

theorem refined_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] (hd : 0 < d) (hk : 0 < k) :
    Jstar μ k ≤ k*(d^2/12)+(d*bell (d/2)*Real.pi+decodeLoss d) := by
  obtain ⟨t,_,he⟩ := choose_offset μ hd
  let S := lattice d t
  let h := channel d t
  have hS := grid_fixed d t
  have hh := channel_meas d t
  have hm : Measurable (squareErr S h) := ((hS.comp measurable_fst).sub
    (hh.comp ((hS.comp measurable_fst).add measurable_snd))).pow_const 2
  have hi : Integrable (fun q : ℝ × ℝ => 2*q.2^2 + 2*d^2) (μ.prod noise) := by
    have hw := (integrable_const (μ := μ) (1:ℝ)).mul_prod
      (((noise_int 2).const_mul 2).add (integrable_const (2*d^2)))
    refine hw.congr (.of_forall fun q => ?_)
    simp only [Pi.add_apply,one_mul]
  have hj : Integrable (squareErr S h) (μ.prod noise) := by
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_eq_abs,squareErr,abs_of_nonneg (sq_nonneg _)]
    exact channel_bound hd t _ _
  apply le_trans (cost_lower hk (show Admissible μ S h from ⟨hS,hh,effort_int hd t,hj⟩))
  apply add_le_add (mul_le_mul_of_nonneg_left he hk.le)
  rw [integral_prod _ hj]
  exact (integral_mono hj.integral_prod_left (integrable_const _)
    (fun x => channel_cost hd t x)).trans_eq (by simp)

end Wits.Gaussian.Stage

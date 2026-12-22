/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13C2Glue

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

open Branch
variable {D : Branch p a b}
namespace Probe
variable {H : Probe D} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

def gapSq (H : Probe D) (M : Mesh a b n) (P : ℝ → ℝ) :=
  ∑ i ∈ Finset.range n, M.width i * avg (fun z =>
    D.w (M.atZ i z)*(H.separate M i z-P (M.atZ i z))^2)

theorem gap_bound (M : Mesh a b n) (hp : M.affine P)
    (hw : ∀ x ∈ Icc a b, |D.w x| ≤ B) (hb : 0 < B)
    (h : ∀ i < n, ∀ z ∈ zone, |(n:ℝ)^2*(H.separate M i z-P (M.atZ i z))| < c) :
    |(n:ℝ)^4*H.gapSq M P| ≤ (b-a)*(B*c^2) := by
  rw [gapSq,Finset.mul_sum,← M.widths, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hs : ContinuousOn (H.separate M i) zone := (chord_cont _ _).continuousOn
  obtain ⟨z,hz,he⟩ := avg_mean ((pull M hi' D.wc).fun_mul
    ((hs.fun_sub (pull M hi' (M.continuous hp))).fun_pow 2))
  rw [he,mul_left_comm,abs_mul,abs_of_pos (M.positive hi')]
  apply mul_le_mul_of_nonneg_left _ (M.positive hi').le
  rw [mul_left_comm,show (n:ℝ)^4 = ((n:ℝ)^2)^2 by ring,←mul_pow,abs_mul,abs_pow]
  have ht := h i hi' z hz
  exact mul_le_mul (hw _ (M.subset hi' (M.z_mem hi' hz)))
    (pow_le_pow_left₀ (abs_nonneg _) ht.le 2) (sq_nonneg _) hb.le

theorem distance_squared (hl : Tendsto L atTop atTop) (hg : ∀ n, D.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) :
    Tendsto (fun n => (L n:ℝ)^4*H.gapSq (M n) (U n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨W,hW,hw⟩ := cont_bound D.wc
  have hab : 0 < b-a := sub_pos.mpr D.ab
  let δ := Real.sqrt (ε / (2*(b-a)*W))
  have hδ : 0 < δ := by unfold δ;positivity
  filter_upwards [continuous_gap hl hg hp hδ] with n hn
  rw [Real.dist_eq, sub_zero]
  apply (gap_bound _ (hp n).2.1 hw hW hn).trans_lt
  unfold δ
  rw [Real.sq_sqrt (by positivity)]
  apply lt_of_eq_of_lt _ (half_lt_self hε)
  field_simp [(show b-a ≠ 0 from hab.ne')]

theorem weighted_distance (hl : Tendsto L atTop atTop) (hg : ∀ n, D.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) :
    Tendsto (fun n => (L n:ℝ)^2*Real.sqrt (H.gapSq (M n) (U n))) atTop (𝓝 0) := by
  have ht := (distance_squared hl hg hp).sqrt
  rw [Real.sqrt_zero] at ht
  refine ht.congr' (.of_forall fun n => ?_)
  rw [Real.sqrt_mul (by positivity),show (L n:ℝ)^4 = ((L n:ℝ)^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _)]
end Probe
end Wits.Gaussian.Spline.Off

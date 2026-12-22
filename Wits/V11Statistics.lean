/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Tilt
public import Wits.V11Energy
public import Wits.Strictness

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

def stable (p : Parameters) (D : Statistic) : Prop :=
  ∀ {V d : ℕ → ℝ → ℝ} {T h : ℝ → ℝ},
  (∀ n, Admissible p.source (V n) (d n)) → Admissible p.source T h → p.cost T h = p.optimum →
  (∀ᵐ x ∂p.source, Tendsto (fun n => V n x) atTop (𝓝 (T x))) →
  Tendsto (fun n => firstSq p (V n) T) atTop (𝓝 0) →
  Tendsto (fun n => D (V n)) atTop (𝓝 (D T))

theorem coord_stable (ha : Signal p A) : stable p (coord p A) := by
  intro V d T h hv ht _ hx hh
  let f := fun n x => ‖(V n x-A x)^2-(T x-A x)^2‖
  let u := fun x => 3*(T x-A x)^2
  let e := fun n x => 2*(V n x-T x)^2
  have iv (n) := signal_sq (hv n)
  have it := signal_sq ht
  have hm (n) : Measurable (f n) := by
    have h1 := (iv n).1
    have h2 := it.1
    have h3 := ha.1
    unfold f
    fun_prop
  have he : Tendsto (fun n => ∫ x, f n x ∂p.source) atTop (𝓝 0) := by
    refine vanishing_integral (b := u) (g := e) hm (fun _ _ => norm_nonneg _)
      ((first_int it ha).const_mul 3) (fun _ => mul_nonneg (by norm_num) (sq_nonneg _))
      (fun n => (first_int (iv n) it).const_mul 2)
      (fun _ _ => mul_nonneg zero_le_two (sq_nonneg _)) ?_ ?_ ?_
    · intro n x
      unfold f e u
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [sq_nonneg (T x-A x),sq_nonneg (V n x-A x),
        sq_nonneg (V n x-2*T x+A x),sq_nonneg (V n x-T x)]
    · filter_upwards [hx] with x htx
      have h0 := (((htx.sub_const (A x)).pow 2).sub_const ((T x-A x)^2)).norm
      rw [sub_self,norm_zero] at h0
      exact h0
    · simp only [e,integral_const_mul]
      simpa only [mul_zero] using! hh.const_mul (2:ℝ)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => norm_nonneg _) ?_
  intro n
  change ‖firstSq p (V n) A - firstSq p T A‖ ≤ _
  unfold firstSq
  rw [← integral_sub (first_int (iv n) ha) (first_int it ha)]
  exact norm_integral_le_integral_norm _

theorem mass_stable (p : Parameters) (b : ℝ) : stable p (mass p b) := by
  intro V d T h hv ht ho hx _
  have haf : ∀ᵐ x ∂p.source, T x ∉ ({-b,b} : Set ℝ) := by
    rw [ae_iff]
    simp only [not_not]
    exact p.optimum_diffuse ht ho ((countable_singleton b).insert _)
  unfold mass
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((measurable_const.indicator measurableSet_Icc).comp (hv n).sig).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with x
    simp only [indicator]
    split <;> norm_num
  filter_upwards [hx,haf] with x htx hne
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at hne
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hne.1 with hl|hl
  · filter_upwards [htx.eventually (gt_mem_nhds hl)] with n hn
    rw [indicator_of_notMem (show T x ∉ Icc (-b) b from fun hv => not_le.mpr hl hv.1),
      indicator_of_notMem (show V n x ∉ Icc (-b) b from fun hv => not_le.mpr (show V n x < -b from hn) hv.1)]
  rcases lt_or_gt_of_ne hne.2 with hu|hu
  · filter_upwards [htx.eventually (Ioo_mem_nhds hl hu)] with n hn
    rw [indicator_of_mem (show T x ∈ Icc (-b) b from ⟨hl.le,hu.le⟩),
      indicator_of_mem (Ioo_subset_Icc_self hn)]
  · filter_upwards [htx.eventually (lt_mem_nhds hu)] with n hn
    rw [indicator_of_notMem (show T x ∉ Icc (-b) b from fun hv => not_le.mpr hu hv.2),
      indicator_of_notMem (show V n x ∉ Icc (-b) b from fun hv => not_le.mpr (show b < V n x from hn) hv.2)]

end Wits.Gaussian.V11

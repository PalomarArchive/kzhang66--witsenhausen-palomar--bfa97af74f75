/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CompactActions

@[expose] public section
/- Local uniform convergence of the first three unnormalized moments
   of the observation kernel, with varying signal and observation. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian
set_option maxHeartbeats 850000

def Loc (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ) := ∀ M ε : ℝ, 0 < ε →
  ∀ᶠ n in atTop, ∀ x, |x| ≤ M → |F n x-G x| < ε

def Moving (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ) := ∀ (k : ℕ → ℕ), Tendsto k atTop atTop →
  ∀ (y : ℕ → ℝ) (x : ℝ), Tendsto y atTop (𝓝 x) →
    Tendsto (fun n => F (k n) (y n)) atTop (𝓝 (G x))

theorem Moving.loc {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (h : Moving F G)
    (hc : Continuous G) : Loc F G := by
  intro M ε hε
  rw [eventually_atTop]
  by_contra! hh
  choose k hk y hy hu using hh
  obtain ⟨x,_,i,hi,ht⟩ := isCompact_Icc.tendsto_subseq
    (x := y) (fun n => abs_le.mp (hy n))
  have he := ((h (k ∘ i) ((tendsto_atTop_mono hk tendsto_id).comp hi.tendsto_atTop)
    (y ∘ i) x ht).sub ((hc.tendsto x).comp ht)).abs
  rw [sub_self,abs_zero] at he
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hε)).exists
  exact (not_lt.mpr (hu (i n))) hn

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : ℕ → ℝ → ℝ} {T : ℝ → ℝ}

theorem kernel_moves (hs : ∀ n, Measurable (S n)) (ht : Measurable T)
    (ha : ∀ᵐ x ∂μ, Tendsto (fun n => S n x) atTop (𝓝 (T x)))
    (K : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry K))
    (hb : ∀ M : ℝ, ∃ C, ∀ y u : ℝ, |y| ≤ M → |K y u| ≤ C) :
    Moving (fun n y => ∫ u, K y u ∂μ.map (S n)) (fun y => ∫ u, K y u ∂μ.map T) := by
  intro k hk y x hy
  obtain ⟨M,hM⟩ := hy.abs.bddAbove_range
  obtain ⟨C,hC⟩ := hb M
  have hh (v : ℝ) : Continuous (K v) :=
    hc.comp ((show Continuous (fun _ : ℝ => v) from continuous_const).prodMk continuous_id)
  have he (n) : (∫ u, K (y n) u ∂μ.map (S (k n))) = ∫ z, K (y n) (S (k n) z) ∂μ :=
    integral_map (hs (k n)).aemeasurable (hh _).aestronglyMeasurable
  simp_rw [he,integral_map ht.aemeasurable (hh x).aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((hh _).measurable.comp (hs _)).aestronglyMeasurable) (integrable_const _)
  · exact fun n => .of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hC _ _ (hM (mem_range_self n))
  · filter_upwards [ha] with z hz
    exact (hc.tendsto (x,T z)).comp (hy.prodMk_nhds (hz.comp hk))

theorem kernel_Q_bound (M y u : ℝ) (h : |y| ≤ M) : |u^2*W y u| ≤ 4+2*M^2 := by
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Wpos y u).le)]
  have he : u^2 ≤ 2*(u-y)^2+2*y^2 := by nlinarith [sq_nonneg (u-2*y)]
  have hy : y^2 ≤ M^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith [mul_le_mul_of_nonneg_right he (Wpos y u).le, weighted_sq y u,
    mul_le_mul_of_nonneg_left (Wle y u) (sq_nonneg y)]

theorem Q_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] : Continuous (Q μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine continuousAt_of_dominated (μ := μ) (F := fun y u => u^2*W y u)
    (.of_forall fun y => (Qint μ y).aestronglyMeasurable) ?_
    (integrable_const (4+2*(|x|+1)^2)) ?_
  · filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ)<1)] with y hy
    refine .of_forall fun u => ?_
    rw [Real.norm_eq_abs]
    apply kernel_Q_bound
    have h := abs_add_le (y-x) x
    rw [sub_add_cancel] at h
    rw [Metric.mem_ball,Real.dist_eq] at hy
    linarith
  · exact .of_forall fun u => (continuous_const.mul
      (show Continuous fun y => W y u by unfold W;fun_prop)).continuousAt

theorem three_moments (hs : ∀ n, Measurable (S n)) (ht : Measurable T)
    (ha : ∀ᵐ x ∂μ, Tendsto (fun n => S n x) atTop (𝓝 (T x))) :
    Moving (fun n => Z (μ.map (S n))) (Z (μ.map T)) ∧
    Moving (fun n => M (μ.map (S n))) (M (μ.map T)) ∧
    Moving (fun n => Q (μ.map (S n))) (Q (μ.map T)) := by
  refine ⟨kernel_moves hs ht ha W ?_ ?_,
    kernel_moves hs ht ha (fun y u => u*W y u) ?_ ?_,
    kernel_moves hs ht ha (fun y u => u^2*W y u) ?_ (fun D => ⟨_,kernel_Q_bound D⟩)⟩
  · unfold Function.uncurry W;fun_prop
  · exact fun _ => ⟨1,fun y u _ => by rw [abs_of_pos (Wpos _ _)];exact Wle y u⟩
  · unfold Function.uncurry W;fun_prop
  · intro D
    refine ⟨1+D,fun y u hy => ?_⟩
    rw [abs_mul,abs_of_pos (Wpos _ _)]
    have h := abs_add_le (u-y) y
    rw [sub_add_cancel] at h
    linarith [mul_le_mul_of_nonneg_right h (Wpos y u).le,weighted_abs y u,
      mul_le_mul_of_nonneg_left (Wle y u) (abs_nonneg y)]
  · unfold Function.uncurry W;fun_prop

theorem density_D (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    deriv (density μ) = fun y => unitFactor*(M μ y-y*Z μ y) := by
  have he : density μ = fun y => unitFactor*Z μ y := funext (density_eq μ)
  rw [he]
  exact funext fun y => ((Zderiv μ y).const_mul unitFactor).deriv

theorem posterior_D (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    deriv (post μ) = fun y =>
      (Q μ y-2*post μ y*M μ y+(post μ y)^2*Z μ y)/Z μ y := by
  ext y
  rw [(posterior_variance μ y).deriv,loss_eq]

theorem local_densities (hs : ∀ n, Measurable (S n)) (ht : Measurable T)
    (ha : ∀ᵐ x ∂μ, Tendsto (fun n => S n x) atTop (𝓝 (T x))) :
    Loc (fun n => density (μ.map (S n))) (density (μ.map T)) ∧
    Loc (fun n => deriv (density (μ.map (S n)))) (deriv (density (μ.map T))) ∧
    Loc (fun n => post (μ.map (S n))) (post (μ.map T)) ∧
    Loc (fun n => deriv (post (μ.map (S n)))) (deriv (post (μ.map T))) := by
  letI : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  letI instMap (n : ℕ) : IsProbabilityMeasure (μ.map (S n)) := (Measure.isProbabilityMeasure_map_iff (hs n).aemeasurable).mpr inferInstance
  obtain ⟨hz,hm,hq⟩ := three_moments hs ht ha
  have hp : Moving (fun n => post (μ.map (S n))) (post (μ.map T)) :=
    fun k hk y x hy => (hm k hk y x hy).div (hz k hk y x hy) (Zpos _ _).ne'
  have cz : Continuous (Z (μ.map T)) := continuous_iff_continuousAt.mpr fun y =>
    (Zderiv _ y).continuousAt
  have cm : Continuous (M (μ.map T)) := continuous_iff_continuousAt.mpr fun y =>
    (Mderiv _ y).continuousAt
  have cp := post_cont (μ.map T)
  simp_rw [density_D, posterior_D]
  refine ⟨Moving.loc ?_ ?_,Moving.loc ?_ ?_,hp.loc cp,Moving.loc ?_ ?_⟩
  · intro k hk y x hy
    simp_rw [density_eq]
    exact (hz k hk y x hy).const_mul _
  · rw [show density (μ.map T) = fun y => unitFactor*Z (μ.map T) y from funext (density_eq _)]
    exact continuous_const.mul cz
  · exact fun k hk y x hy => ((hm k hk y x hy).sub (hy.mul (hz k hk y x hy))).const_mul _
  · fun_prop
  · intro k hk y x hy
    have v := hp k hk y x hy
    exact (((hq k hk y x hy).sub ((v.const_mul 2).mul (hm k hk y x hy))).add
      ((v.pow 2).mul (hz k hk y x hy))).div (hz k hk y x hy) (Zpos _ _).ne'
  · have cq := Q_cont (μ.map T)
    exact Continuous.div (by fun_prop) cz fun x => (Zpos _ _).ne'
end Wits.Gaussian

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Packets

@[expose] public section
/- S3.6. Divide both costs by the probability of the replaced event.
   Integrate the pointwise posterior projection against Lebesgue measure. -/
open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace Wits.Gaussian.Packet
set_option maxHeartbeats 1300000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {A : Set ℝ}
    {S h : ℝ → ℝ} {K : ℝ}

theorem integrate_mix (ha : μ A ≠ 0) (hb : μ Aᶜ ≠ 0) (hs : Measurable S)
    (hi : Integrable (fun x => S x ^ 2) μ) (v : ℝ)
    (hd : Admissible (ProbabilityTheory.cond μ A) S (mix μ A S v)) :
    L μ A S (mix μ A S v)+R (mix μ A S v) v =
    ∫ y, harm (P μ A S y) (φ v y)*(v-H μ A S y)^2 := by
  obtain ⟨C,hc,hg⟩ := mix_growth ha hb hs hi v
  have hf := mix_cont ha hb hs v
  have ht := translated_int v hf.measurable (R_integrable hf hc hg v)
  rw [L,translated v hf.measurable,← integral_add (excess_int ha hd) ht]
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_comm ((v-mix μ A S v y)^2)]
  have he := square _ _ (H μ A S y) v (mix μ A S v y) (P_pos ha hb hs y) (phi_pos v y).le
  simpa [mix,excess,φ] using he

theorem compare_after_split (hA : MeasurableSet A) (ha : μ A ≠ 0) (hb : μ Aᶜ ≠ 0)
    (hx : Integrable (fun x : ℝ => x^2) μ) (ho : Admissible μ S h)
    (hmin : J μ K S h = Jstar μ K) (hk : 0 < K) (v : ℝ) :
    mass μ A * (∫ x, row K (R h) x (S x) ∂ProbabilityTheory.cond μ A) +
      (∫ x, row K (R h) x (S x) ∂ProbabilityTheory.cond μ Aᶜ) ≤
    mass μ A * (∫ x, row K (R (mix μ A S v)) x (S x) ∂ProbabilityTheory.cond μ A) +
      (∫ x, row K (R (mix μ A S v)) x v ∂ProbabilityTheory.cond μ Aᶜ) := by
  classical
  let U := A.piecewise S (fun _ => v)
  let d := mix μ A S v
  have hi := (signal_moment hx ho).1
  obtain ⟨C,hc,hg⟩ := mix_growth ha hb ho.sig hi v
  have hu : Integrable (fun x => (U x)^2) μ := by
    have hp := Integrable.piecewise hA.nullMeasurableSet hi.integrableOn
      ((integrable_const (μ := μ) (v^2)).integrableOn)
    refine hp.congr (.of_forall fun x => ?_)
    by_cases hx' : x ∈ A <;> simp [U,Set.piecewise,hx']
  have hd : Admissible μ U d := moment_policy hx
    (Measurable.piecewise hA ho.sig measurable_const) hu (mix_cont ha hb ho.sig v) hc hg
  have hj := hmin.le.trans (cost_lower hk hd)
  rw [J_row ho,J_row hd, split_avg hA ha hb (row_int ho K),
    split_avg hA ha hb (row_int hd K)] at hj
  have hl : (∫ x, row K (R d) x (U x) ∂ProbabilityTheory.cond μ A) =
      ∫ x, row K (R d) x (S x) ∂ProbabilityTheory.cond μ A := by
    apply integral_congr_ae
    filter_upwards [ae_cond_mem hA] with x hx'
    simp [U,piecewise,hx']
  have hr : (∫ x, row K (R d) x (U x) ∂ProbabilityTheory.cond μ Aᶜ) =
      ∫ x, row K (R d) x v ∂ProbabilityTheory.cond μ Aᶜ := by
    apply integral_congr_ae
    filter_upwards [ae_cond_mem hA.compl] with x hx'
    simp [U,piecewise,show x ∉ A from hx']
  rw [hl,hr] at hj
  have hn : 0 < μ.real Aᶜ := ENNReal.toReal_pos hb (measure_ne_top _ _)
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc,mass,mul_div_cancel₀ _ hn.ne']
  exact hj

theorem replacement (hA : MeasurableSet A) (ha : μ A ≠ 0) (hb : μ Aᶜ ≠ 0)
    (hx : Integrable (fun x : ℝ => x^2) μ) (ho : Admissible μ S h)
    (hmin : J μ K S h = Jstar μ K) (hk : 0 < K)
    (hc : Continuous h) {C : ℝ} (hp : 0 ≤ C) (hg : ∀ y, |h y| ≤ 2*|y|+C) (v : ℝ) :
    (∫ x, row K (R h) x (S x) ∂ProbabilityTheory.cond μ Aᶜ) + L μ A S h ≤
    K*(∫ x, (v-x)^2 ∂ProbabilityTheory.cond μ Aᶜ) +
      ∫ y, harm (P μ A S y) (φ v y)*(v-H μ A S y)^2 := by
  letI := cond_isProbabilityMeasure ha
  letI := cond_isProbabilityMeasure hb
  have hi := (signal_moment hx ho).1
  have hv := cond_integrable ha hi
  have hu := cond_integrable ha hx
  have hl := moment_policy hu ho.sig hv hc hp hg
  obtain ⟨D,hd,hq⟩ := mix_growth ha hb ho.sig hi v
  have hm := moment_policy hu ho.sig hv (mix_cont ha hb ho.sig v) hd hq
  have hr := moment_policy (cond_integrable hb hx) (S := fun _ => v)
      measurable_const (integrable_const _) (mix_cont ha hb ho.sig v) hd hq
  have hw := compare_after_split hA ha hb hx ho hmin hk v
  rw [← J_row hl,← J_row hm, retained_formula ha hx hl,retained_formula ha hx hm] at hw
  have he : (∫ x, row K (R (mix μ A S v)) x v ∂ProbabilityTheory.cond μ Aᶜ) =
      K*(∫ x, (v-x)^2 ∂ProbabilityTheory.cond μ Aᶜ)+R (mix μ A S v) v := by
    unfold row
    rw [integral_add (hr.effort.const_mul _) (integrable_const _),integral_const_mul]
    simp [Measure.real]
  rw [he] at hw
  rw [← integrate_mix ha hb ho.sig hi v hm]
  linarith

theorem loss_lower (ha : μ A ≠ 0) (hb : μ Aᶜ ≠ 0)
    (ho : Admissible (ProbabilityTheory.cond μ A) S h)
    (hc : Continuous h) {C : ℝ} (hp : 0 ≤ C) (hg : ∀ y, |h y| ≤ 2*|y|+C)
    {g u l : ℝ} (hg' : ∀ y ∈ Ici l, H μ A S y ≤ g) (hu : g ≤ u)
    {w : ℝ} (hw : 0 ≤ w) :
    (u-g)^2*(∫ y in Ici l, harm (P μ A S y) (w*φ u y)) - w*R h u ≤ L μ A S h := by
  let f := fun y => excess μ A S h y+w*((u-h y)^2*φ u y)
  have hi := excess_int ha ho
  have hj := translated_int u ho.recv (R_integrable hc hp hg u)
  have hf : Integrable f := hi.add (hj.const_mul w)
  have hp' := P_pos ha hb ho.sig
  have hm (y) : 0 ≤ w * φ u y := mul_nonneg hw (phi_pos _ _).le
  have hn (y) : 0 ≤ harm (P μ A S y) (w*φ u y) :=
    div_nonneg (mul_nonneg (hp' y).le (hm y)) (add_nonneg (hp' y).le (hm y))
  have he : (∫ y, f y) = L μ A S h + w*R h u := by
    unfold f L φ
    rw [translated u ho.recv,integral_add hi (hj.const_mul w),integral_const_mul]
  apply sub_le_iff_le_add.mpr
  rw [← he,← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := Ici l) hf (.of_forall fun y =>
    add_nonneg (mul_nonneg (hp' y).le (sq_nonneg _))
      (mul_nonneg hw (mul_nonneg (sq_nonneg _) (phi_pos _ _).le))))
  refine integral_mono_of_nonneg (.of_forall fun y => mul_nonneg (sq_nonneg _) (hn y))
    hf.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  have hs := square _ _ (H μ A S y) u (h y) (hp' y) (hm y)
  have h1 := pow_le_pow_left₀ (sub_nonneg.mpr hu) (sub_le_sub_left (hg' y hy) u) 2
  have h2 := mul_le_mul_of_nonneg_left h1 (hn y)
  have h3 := mul_nonneg (add_nonneg (hp' y).le (hm y))
    (sq_nonneg (h y-mean (P μ A S y) (w*φ u y) (H μ A S y) u))
  unfold f excess
  linarith
end Wits.Gaussian.Packet

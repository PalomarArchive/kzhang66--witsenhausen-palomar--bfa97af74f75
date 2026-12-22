/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Support
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section
/- Full-sequence criterion after Lemma 2.1. Zero noise transform
   gives the signal law. The identity gives the actual observation law. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian
open Search
set_option maxHeartbeats 940000

theorem all_subsequences {u : ℕ → ℝ} {x : ℝ}
    (h : ∀ k : ℕ → ℕ, StrictMono k → ∃ i : ℕ → ℕ, StrictMono i ∧
      Tendsto (fun n => u (k (i n))) atTop (𝓝 x)) : Tendsto u atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra h'
  obtain ⟨k,hk,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h')
  obtain ⟨i,_,hi⟩ := h k hk
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hi ε hε).exists
  exact hbad (i n) hn

def WeakLimit (μ : ℕ → Measure ℝ) :=
  ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ f : BoundedContinuousFunction ℝ ℝ,
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν))

namespace Parameters
variable (p : Parameters) {S h : ℕ → ℝ → ℝ} {T d Z : ℝ → ℝ}

def law (Z T : ℝ → ℝ) :=
  (p.source.prod noise).map (fun w => T w.1 + Z w.2)

theorem law_zero (ht : Measurable T) : p.law (fun _ => 0) T = p.source.map T := by
  unfold law
  simp only [add_zero]
  change (p.source.prod noise).map (T ∘ Prod.fst) = _
  rw [← Measure.map_map ht measurable_fst]
  simp

theorem law_char (ht : Measurable T) (t : ℝ) :
    charFun (p.law id T) t = charFun (p.source.map T) t * charFun noise t := by
  let f := fun x : ℝ => Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I)
  have hf : Continuous f := by unfold f;fun_prop
  rw [charFun_apply_real,charFun_apply_real,charFun_apply_real,law,
    integral_map (by fun_prop) hf.aestronglyMeasurable,
    integral_map ht.aemeasurable hf.aestronglyMeasurable, ← integral_prod_mul]
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  change f (T w.1+w.2) = f (T w.1)*f w.2
  simp only [f,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]

theorem deconvolution {U : ℝ → ℝ} (ht : Measurable T) (hu : Measurable U)
    (he : p.law id T = p.law id U) : p.source.map T = p.source.map U := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ := p.source) ht.aemeasurable).mpr inferInstance
  letI := (Measure.isProbabilityMeasure_map_iff (μ := p.source) hu.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  funext t
  have hx : charFun noise t ≠ 0 := by
    rw [noise,charFun_gaussianReal]; exact Complex.exp_ne_zero _
  exact mul_right_cancel₀ hx ((p.law_char ht t).symm.trans
    ((congrArg (fun μ => charFun μ t) he).trans (p.law_char hu t)))

theorem law_test (hz : Measurable Z) (hs : ∀ n, Measurable (S n)) (ht : Measurable T)
    (hlim : ∀ᵐ w ∂p.source.prod noise, Tendsto (fun n => S n w.1) atTop (𝓝 (T w.1)))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂p.law Z (S n)) atTop (𝓝 (∫ x, f x ∂p.law Z T)) := by
  have he (A : ℝ → ℝ) (ha : Measurable A) :
      (∫ x, f x ∂p.law Z A) = ∫ w, f (A w.1+Z w.2) ∂p.source.prod noise :=
    integral_map (φ := fun w : ℝ × ℝ => A w.1 + Z w.2) (by fun_prop) f.continuous.aestronglyMeasurable
  simp_rw [he _ ht, fun n => he _ (hs n)]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro n
    have hm := hs n
    exact (f.continuous.measurable.comp (by fun_prop)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => .of_forall fun _ => f.norm_coe_le_norm _
  filter_upwards [hlim] with w hw
  exact (f.continuous.tendsto _).comp (hw.add_const (Z w.2))

theorem mse_subseq (ha : ∀ n, Admissible p.source (S n) (h n))
    (ht : Admissible p.source T d)
    (hc : Tendsto (fun n => p.mse (S n) (h n) T d) atTop (𝓝 0)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ᵐ w ∂p.source.prod noise,
      Tendsto (fun n => S (i n) w.1) atTop (𝓝 (T w.1)) := by
  let m := fun n (w : ℝ × ℝ) => (S n w.1-T w.1)^2 + (executed (S n) (h n) w-executed T d w)^2
  have hi (n : ℕ) : Integrable (m n) (p.source.prod noise) := by
    have h₁ := (p.energy_integral (ha n)).1
    have h₂ := (p.energy_integral ht).1
    apply ((h₁.add h₂).const_mul (6/p.k^2+4)).mono'
    · have hs := (ha n).sig
      have hh := (ha n).recv
      have hT := ht.sig
      have hd := ht.recv
      unfold m executed
      apply Measurable.aestronglyMeasurable
      fun_prop
    refine .of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ m n w from add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact p.energy_comparison _ _ _ _ _
  obtain ⟨i,hk,hv⟩ := loss_subseq hi (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hc
  refine ⟨i,hk,?_⟩
  filter_upwards [hv] with w hw
  have hq : Tendsto (fun n => (S (i n) w.1-T w.1)^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
       (fun _ => sq_nonneg _) (fun _ => le_add_of_nonneg_right (sq_nonneg _))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using hq.sqrt

theorem weak_of_mse (hz : Measurable Z) (ha : ∀ n, Admissible p.source (S n) (h n))
    (ht : Admissible p.source T d)
    (hc : Tendsto (fun n => p.mse (S n) (h n) T d) atTop (𝓝 0)) :
    WeakLimit (fun n => p.law Z (S n)) := by
  have hm := ht.sig
  refine ⟨p.law Z T,?_,?_⟩
  · unfold law
    refine (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
    fun_prop
  intro f
  apply all_subsequences
  intro k hk
  obtain ⟨i,hi,he⟩ := p.mse_subseq (S := S ∘ k) (h := h ∘ k) (fun n => ha (k n)) ht
    (hc.comp hk.tendsto_atTop)
  exact ⟨i,hi,p.law_test (S := S ∘ k ∘ i) hz (fun n => (ha _).sig) ht.sig he f⟩
end Parameters
end Wits.Gaussian

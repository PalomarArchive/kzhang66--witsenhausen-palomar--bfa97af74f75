/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11SpikeQuadratic
public import Wits.V11SpikeGain

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace Spike
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S H G : ℝ → ℝ} {E : ℕ → Set ℝ} {s v w d L : ℝ}
theorem two_scales {ε δ m u v a b d t c : ℝ} (he : 0 < ε)
    (heq : ε * (8*(b+12*d^2)) = a)
    (h1 : a*m ≤ u) (h2 : |u-d^2*c| ≤ 4*ε*(m*(b+4*d^2)))
    (h3 : |v-t^2*c| ≤ 4*ε*(m*(b+4*t^2))) (hr : m*(b+4*t^2) < δ)
    (ht : t^2*m = δ/8) : a*δ/16 ≤ d^2*v := by
  have h4 := mul_le_mul_of_nonneg_left
    ((abs_le.mp h3).1.trans' (neg_le_neg (mul_le_mul_of_nonneg_left hr.le
      (show 0 ≤ 4*ε by positivity)))) (sq_nonneg d)
  have h5 := mul_le_mul_of_nonneg_left
    (show a*m-d^2*c ≤ 4*ε*(m*(b+4*d^2)) by linarith only [h1,(abs_le.mp h2).2])
    (sq_nonneg t)
  have h6 : a*(δ/8)-t^2*d^2*c ≤ 4*ε*(δ/8)*(b+4*d^2) := by
    rw [← ht]
    linarith only [h5]
  linarith only [h6,h4,congrArg (fun x : ℝ => x*δ) heq]

theorem scales_impossible {m : ℕ → ℝ} {f : ℕ → ℝ → ℝ} (h : Approximable m f b)
    (hb : 0 < b) (hm : ∀ n, 0 < m n) (hl : Tendsto m atTop (𝓝 0))
    (ha : 0 < a) (hf : ∀ᶠ n in atTop, a * m n ≤ f n d)
    (hv : ∀ t : ℕ → ℝ, Tendsto (fun n => f n (t n)) atTop (𝓝 0)) : False := by
  obtain ⟨C,hh⟩ := h
  let ε := a / (8*(b+12*d^2))
  have he : 0 < ε := by unfold ε;positivity
  have heq : ε*(8*(b+12*d^2)) = a := div_mul_cancel₀ _ (by positivity)
  obtain ⟨δ,hδ,hj⟩ := hh ε he
  let t := fun n => Real.sqrt ((δ/8)/(m n))
  have he' (n) : (t n)^2*m n = δ/8 := by
    unfold t
    rw [Real.sq_sqrt (div_nonneg (by positivity) (hm n).le),div_mul_cancel₀ _ (hm n).ne']
  have hs := hl.mul_const (b+4*d^2)
  have hu := hl.mul_const b
  have hw := (hv t).const_mul (d^2)
  simp only [zero_mul,mul_zero] at hs hu hw
  have h0 : 0 < a*δ/16 := by positivity
  have hd : 0 < δ/2 := by positivity
  apply (not_le.mpr h0)
  refine ge_of_tendsto hw ?_
  filter_upwards [hs.eventually (gt_mem_nhds hδ),hu.eventually (gt_mem_nhds hd),hf]
    with n h1 h2 h3
  have h4 : m n*(b+4*(t n)^2) < δ := by linarith only [h2,he' n]
  exact two_scales he heq h3 (hj _ _ h1) (hj _ _ h4) h4 (he' n)

theorem theorem_S29_3 {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hx : Integrable (fun x => x^2) μ) (hs : Finite μ S) (K : ℝ) :
    ¬ HasExpansion μ K hs := by
  intro hh
  obtain ⟨E,L,he⟩ := rare_sets μ hs.meas
  obtain ⟨s,d,a,ha,hf⟩ := he.spread hx hs
  refine scales_impossible (he.approximable hx hs hh s) (size_pos s L) he.pos he.small ha hf ?_
  intro t
  have hl := ((he.continuity hx hs (fun n => s+t n)).add
    (he.continuity hx hs (fun n => s-t n))).sub
    ((he.continuity hx hs (fun _ => s)).const_mul 2)
  rw [← two_mul,sub_self] at hl
  exact hl

end Spike

end Wits.Gaussian.V11

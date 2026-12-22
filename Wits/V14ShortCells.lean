/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14CompactFit
public import Wits.V13DesignCell

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search
variable {p : Parameters} {r s : Bits} {x u v A α : ℝ} {K : Set ℝ}
open V11
variable {q : ℕ → Bits} {U H : ℕ → ℝ → ℝ}
open V13.Design
variable {c b ε γ ℓ : ℝ} {f g T : ℝ → ℝ} {B : ℕ → ℝ → ℝ}

theorem translated_regular (hl : 0 < ℓ)
    (ha : ∀ z ∈ span ℓ, AnalyticAt ℝ f (c+z)) :
    Regular ℓ (fun z => f (c+z)) (fun z => deriv f (c+z))
      (fun z => deriv (deriv f) (c+z)) := by
  have h (z : ℝ) : HasDerivAt (fun t => c+t) 1 z := (hasDerivAt_id' z).const_add c
  refine ⟨hl,?_,?_,?_⟩
  · intro z hz
    simpa only [Function.comp_def,mul_one] using
      ((ha z hz).differentiableAt.hasDerivAt.comp z (h z))
  · intro z hz
    simpa only [Function.comp_def,mul_one] using
      ((ha z hz).deriv.differentiableAt.hasDerivAt.comp z (h z))
  · intro z hz
    exact ((ha z hz).deriv.deriv.continuousAt.comp (h z).continuousAt).continuousWithinAt

theorem uniform_width (hc : IsCompact K) (ht : ContinuousOn T K)
    (hu : uniform_two B T K) (hg : 0 < γ) (b : ℝ) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ c ℓ : ℝ, 0 < ℓ → ℓ ≤ δ →
      (∀ z ∈ span ℓ, c+z ∈ K) →
      (∀ z ∈ span ℓ, AnalyticAt ℝ (B n) (c+z)) ∧
      (∀ z ∈ span ℓ, |B n (c+z)-B n (c+0)| ≤ γ/8) ∧ b^2*ℓ^4 ≤ γ^2 := by
  obtain ⟨d,hd,hD⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hc.uniformContinuousOn_of_continuous ht) (γ/32) (by positivity)
  have he : Continuous (fun l : ℝ => b^2*l^4) := by fun_prop
  have hl : ∀ᶠ l in 𝓝 (0:ℝ), b^2*l^4 < γ^2 :=
    (he.tendsto 0).eventually_lt_const (by simp; positivity)
  obtain ⟨u,hup,hu'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (show {l : ℝ | b^2*l^4 < γ^2} ∈ 𝓝[>] (0:ℝ) from mem_nhdsWithin_of_mem_nhds hl)
  refine ⟨min d u,lt_min hd hup,?_⟩
  filter_upwards [hu (γ/32) (by positivity)] with n hn
  intro c ℓ hpos hδ hI
  have hz0 : (0:ℝ) ∈ span ℓ := ⟨by linarith,by linarith⟩
  refine ⟨fun z hz => (hn _ (hI z hz)).1,?_,(show b^2*ℓ^4 < γ^2 from
    hu' ⟨hpos,(le_min_iff.mp hδ).2⟩).le⟩
  intro z hz
  have hd' : dist (c+z) (c+0) ≤ d := by
    rw [Real.dist_eq,add_sub_add_left_eq_sub,sub_zero,abs_le]
    constructor <;> linarith [hz.1,hz.2,(le_min_iff.mp hδ).1]
  have hs := hD _ (hI z hz) _ (hI 0 hz0) hd'
  rw [Real.dist_eq] at hs
  have h1 := abs_lt.mp (hn _ (hI z hz)).2.1
  have h2 := abs_lt.mp (hn _ (hI 0 hz0)).2.1
  rw [abs_le] at hs ⊢
  constructor <;> linarith

end Wits.Gaussian.V14

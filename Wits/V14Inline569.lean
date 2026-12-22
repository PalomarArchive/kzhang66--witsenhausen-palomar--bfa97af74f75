/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Growth

@[expose] public section
/- v14, line 569. A local change can affect the posterior nonlocally.
   Pointwise change at *every* observation does not follow. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Wits.Gaussian.V14.Inline569
open Parameters
set_option maxHeartbeats 900000

/-- Zero is preserved by every measurable odd signal's fitted receiver. -/
theorem fit_zero_of_odd (p : Parameters) {S : ℝ → ℝ} (hm : Measurable S)
    (ho : ∀ x, S (-x) = -S x) : p.fit S 0 = 0 := by
  have hflip : p.source.map (fun x => -x) = p.source := by
    unfold source
    simpa only [neg_zero] using! (gaussianReal_map_neg (μ := 0) (v := ⟨p.σ^2,sq_nonneg _⟩))
  have hg : Measurable (fun u => u * W 0 u) := measurable_id.mul (Wcont 0).measurable
  have hi := integral_map (μ := p.source) measurable_neg.aemeasurable
    (hg.comp hm).aestronglyMeasurable
  rw [hflip] at hi
  have hzero : M (p.source.map S) 0 = 0 := by
    rw [M,integral_map hm.aemeasurable hg.aestronglyMeasurable]
    simp only [Function.comp_apply,ho,W,sub_zero,neg_sq,neg_mul,integral_neg] at hi
    simp only [W,sub_zero]
    linarith
  rw [fit,post,hzero,zero_div]

/-- A symmetric piecewise linear change supported in [-a,a]. -/
def warp (a x : ℝ) : ℝ :=
  x + (|x+a| - |x-a| - (|2*x+a| - |2*x-a|))/8

theorem warp_odd (a x : ℝ) : warp a (-x) = -warp a x := by
  unfold warp
  rw [show -x+a = -(x-a) by ring,show -x-a = -(x+a) by ring,
    show 2*(-x)+a = -(2*x-a) by ring,show 2*(-x)-a = -(2*x+a) by ring]
  simp only [abs_neg]
  ring

theorem warp_outside {a x : ℝ} (ha : 0 < a) (hx : a ≤ |x|) : warp a x = x := by
  rcases le_abs.mp hx with h|h
  · unfold warp
    rw [abs_of_nonneg (show 0 ≤ x+a by linarith),abs_of_nonneg (show 0 ≤ x-a by linarith),
      abs_of_nonneg (show 0 ≤ 2*x+a by linarith),abs_of_nonneg (show 0 ≤ 2*x-a by linarith)]
    ring
  · unfold warp
    rw [abs_of_nonpos (show x+a ≤ 0 by linarith),abs_of_nonpos (show x-a ≤ 0 by linarith),
      abs_of_nonpos (show 2*x+a ≤ 0 by linarith),abs_of_nonpos (show 2*x-a ≤ 0 by linarith)]
    ring

theorem warp_inside {a x : ℝ} (hx : x ∈ Ioo 0 (a/2)) : warp a x = 3*x/4 := by
  obtain ⟨hx,hx'⟩ := hx
  unfold warp
  rw [abs_of_nonneg (show 0 ≤ x+a by linarith),abs_of_nonpos (show x-a ≤ 0 by linarith),
    abs_of_nonneg (show 0 ≤ 2*x+a by linarith),abs_of_nonpos (show 2*x-a ≤ 0 by linarith)]
  ring

theorem warp_increasing (a : ℝ) : StrictMono (warp a) := by
  intro x y h
  have h₁ := abs_sub_abs_le_abs_sub (x+a) (y+a)
  have h₂ := abs_sub_abs_le_abs_sub (y-a) (x-a)
  have h₃ := abs_sub_abs_le_abs_sub (2*y+a) (2*x+a)
  have h₄ := abs_sub_abs_le_abs_sub (2*x-a) (2*y-a)
  rw [abs_of_nonpos (show x+a-(y+a) ≤ 0 by linarith)] at h₁
  rw [abs_of_nonneg (show 0 ≤ y-a-(x-a) by linarith)] at h₂
  rw [abs_of_nonneg (show 0 ≤ 2*y+a-(2*x+a) by linarith)] at h₃
  rw [abs_of_nonpos (show 2*x-a-(2*y-a) ≤ 0 by linarith)] at h₄
  unfold warp
  linarith

open V11

theorem warp_nonnegative {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    0 ≤ warp a x ∧ warp a x ≤ x := by
  constructor
  · have hz : warp a 0 = 0 := by simp [warp]
    exact hz ▸ (warp_increasing a).monotone hx
  by_cases h : a ≤ x
  · exact (warp_outside ha (h.trans (le_abs_self _))).le
  by_cases hh : 2*x ≤ a
  · unfold warp
    rw [abs_of_nonneg (show 0 ≤ x+a by linarith),abs_of_nonpos (show x-a ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ 2*x+a by linarith),abs_of_nonpos (show 2*x-a ≤ 0 by linarith)]
    linarith
  unfold warp
  rw [abs_of_nonneg (show 0 ≤ x+a by linarith),abs_of_nonpos (show x-a ≤ 0 by linarith),
    abs_of_nonneg (show 0 ≤ 2*x+a by linarith),abs_of_nonneg (show 0 ≤ 2*x-a by linarith)]
  linarith

theorem warp_square {a : ℝ} (ha : 0 < a) {T : ℝ → ℝ} (hm : Monotone T)
    (ho : ∀ x, T (-x) = -T x) (x : ℝ) : T (warp a x)^2 ≤ T x^2 := by
  have ht : T 0 = 0 := by
    have h := ho 0
    rw [neg_zero] at h
    linarith
  have h (y : ℝ) (hy : 0 ≤ y) : T (warp a y)^2 ≤ T y^2 := by
    obtain ⟨hs,hl⟩ := warp_nonnegative ha hy
    exact pow_le_pow_left₀ (ht ▸ hm hs) (hm hl) _
  rcases le_total 0 x with hx|hx
  · exact h _ hx
  simpa only [warp_odd,ho,neg_sq] using h (-x) (by linarith)

/-- The change can have arbitrarily small support on a single continuous
    increasing branch. It is nonzero throughout a positive-mass interval.
    Both controllers have finite cost, with the actual fitted receivers. -/
theorem local_change {p : Parameters} {a : ℝ} (ha : 0 < a) {T : ℝ → ℝ}
    (hc : Continuous T) (ht : StrictMono T) (ho : ∀ x, T (-x) = -T x)
    (hi : Integrable (fun x => T x^2) p.source) :
    ∃ S : ℝ → ℝ, Continuous S ∧ StrictMono S ∧ (∀ x, S (-x) = -S x) ∧
      (∀ x, a ≤ |x| → S x = T x) ∧
      0 < p.source (Ioo 0 (a/2)) ∧ (∀ x ∈ Ioo 0 (a/2), S x < T x) ∧
      Admissible p.source T (p.fit T) ∧ Admissible p.source S (p.fit S) ∧
      p.fit S 0 = p.fit T 0 ∧ p.fit T 0 = 0 := by
  let S := T ∘ warp a
  have hs : Continuous S := hc.comp (by unfold warp; fun_prop)
  have hso (x : ℝ) : S (-x) = -S x := by simp only [S,Function.comp_apply,warp_odd,ho]
  have hi' : Integrable (fun x => S x^2) p.source := by
    apply hi.mono' (hs.pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,Pi.pow_apply,abs_sq]
    exact warp_square ha ht.monotone ho x
  have h0 := fit_zero_of_odd p hc.measurable ho
  refine ⟨S,hs,ht.comp (warp_increasing a),hso,?_,?_,?_,
    fit_ok ⟨hc.measurable,hi⟩,fit_ok ⟨hs.measurable,hi'⟩,
    (fit_zero_of_odd p hs.measurable hso).trans h0.symm,h0⟩
  · intro x hx
    simp only [S,Function.comp_apply,warp_outside ha hx]
  · apply pos_iff_ne_zero.mpr
    intro h
    have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos h
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h'
    linarith
  · intro x hx
    apply ht
    rw [warp_inside hx]
    linarith [hx.1]

theorem identity_change (p : Parameters) {a : ℝ} (ha : 0 < a) :
    ∃ S : ℝ → ℝ, Continuous S ∧ StrictMono S ∧ (∀ x, S (-x) = -S x) ∧
      (∀ x, a ≤ |x| → S x = x) ∧
      0 < p.source (Ioo 0 (a/2)) ∧ (∀ x ∈ Ioo 0 (a/2), S x < x) ∧
      Admissible p.source id (p.fit id) ∧ Admissible p.source S (p.fit S) ∧
      p.fit S 0 = p.fit id 0 ∧ p.fit id 0 = 0 :=
  local_change (p := p) (T := id) ha continuous_id strictMono_id (fun _ => rfl) p.source_moment.1

end Wits.Gaussian.V14.Inline569

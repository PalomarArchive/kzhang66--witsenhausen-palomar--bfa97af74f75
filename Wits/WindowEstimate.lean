/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.InsideWindow

@[expose] public section
/- Integrated, uniform two-action error. The extra factor on the
   discarded region is constant for fixed plant parameters. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Cutoff
set_option maxHeartbeats 1200000
variable (p : Parameters)

theorem integrate_split {S d T h : ℝ → ℝ} (ha : Admissible p.source S d)
    (hb : Admissible p.source T h) {f g : ℝ → ℝ}
    (hf : Integrable f p.source) (hg : Integrable g noise)
    (hu : ∀ x ∉ range p.x, ∀ z, loss2 S d T h (x,z) ≤ f x + g z) :
    p.mse S d T h ≤ (∫ x, f x ∂p.source)+(∫ z, g z ∂noise) := by
  have hn : ∀ᵐ x ∂p.source, x ∉ range p.x := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using (countable_range p.x).measure_zero p.source
  change (∫ w, loss2 S d T h w ∂p.source.prod noise) ≤ _
  rw [integral_prod _ (p.loss2_int ha hb)]
  have hi := hf.add (integrable_const (μ := p.source) (∫ z, g z ∂noise))
  have hh : (∫ x, f x ∂p.source)+(∫ z, g z ∂noise) =
      ∫ x, f x+(∫ z, g z ∂noise) ∂p.source := by
    rw [integral_add hf (integrable_const _)]
    simp
  rw [hh]
  refine integral_mono_ae (p.loss2_int ha hb).integral_prod_left hi ?_
  filter_upwards [hn] with x hx
  have hl := integral_mono_of_nonneg
    (f := fun z => loss2 S d T h (x,z)) (.of_forall (fun z => add_nonneg (sq_nonneg _) (sq_nonneg _)))
    ((integrable_const (f x)).add hg) (.of_forall (hu x hx))
  simp only [Pi.add_apply,integral_add (integrable_const _) hg] at hl
  simpa using hl

def center (r : Bits) (m t x : ℝ) :=
  p.multiplier m * (window (p.T r) (m/8) t x + t/(2*p.k^2))+8*t^2

theorem center_nn (r : Bits) {m t : ℝ} (hm : 0 ≤ m) (ht : 0 < t) (x : ℝ) :
    0 ≤ p.center r m t x :=
  add_nonneg (mul_nonneg (p.multiplier_nn hm)
    (add_nonneg (window_nn (p.T_mono _) ht.le _ _) (by positivity))) (by positivity)

theorem center_int (r : Bits) {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    Integrable (p.center r m t) p.source :=
  (((window_int (p.T_mono _) (by positivity : 0 ≤ m/8) t p.source).add
    (integrable_const _)).const_mul _).add (integrable_const _)

theorem center_bound {m q : ℕ} (hc : p.Checks q m) (r : Bits)
    {t : ℝ} (ht : 0 < t) (hs : t ≤ 1) :
    (∫ x, p.center r m t x ∂p.source) ≤
      p.multiplier m*(p.maxDensity*(2*t*m)+t/(2*p.k^2))+8*t^2 := by
  have hi := window_int (p.T_mono r) (by positivity : 0 ≤ (m:ℝ)/8) t p.source
  have hu := p.window_source (p.T_mono r) (by positivity : 0 ≤ (m:ℝ)/8) ht.le
    (fun _ hx => p.shift_cap hc hs hx r)
  unfold center
  erw [integral_add ((hi.add (integrable_const (t/(2*p.k^2)))).const_mul (p.multiplier m)) (integrable_const (8*t^2)),
    integral_const_mul,integral_add hi (integrable_const _)]
  simp [integral_const]
  exact mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) (p.multiplier_nn (Nat.cast_nonneg m))

def coverCoeff (m : ℝ) :=
  p.multiplier m*(p.maxDensity*(2*m)+1/(2*p.k^2))+8+2*p.tailFactor

theorem cover_estimate {m q : ℕ} (hc : p.Checks q m) {r v S h}
    (he : p.Evaluation q m r v S h) (hf : p.F r = p.optimum)
    (hu : ∀ x, |S x| ≤ 2*|x|+p.growthCap)
    (hd : ∀ y, |h y| ≤ 2*|y|+p.growthCap)
    {t : ℝ} (ht : 0 < t) (hs : t ≤ 1) (ht' : η q ≤ t^2) :
    p.mse S h (p.T r) (p.d r) ≤ p.coverCoeff m*t := by
  have hh := p.center_int r (Nat.cast_nonneg m) t
  have ht1 := p.srcTail_int m
  have ht2 := tail_integrable (Nat.cast_nonneg (α := ℝ) m) (show 0 ≤ p.σ+1 by linarith [p.hs])
  have h0 := p.tailFactor_nn
  apply (p.integrate_split he.adm (p.decoded r).1
    (hh.add (ht1.const_mul p.tailFactor)) (ht2.const_mul p.tailFactor) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add hh (ht1.const_mul _),integral_const_mul,integral_const_mul]
    have h1 : tau q ≤ t := by unfold tau;nlinarith
    have h2 := mul_le_mul_of_nonneg_left (hc.source.trans h1) h0
    have h3 := mul_le_mul_of_nonneg_left (hc.noiseTail.trans h1) h0
    unfold coverCoeff
    have hc1 := p.center_bound hc r ht hs
    simp only [div_eq_mul_inv] at hc1 ⊢
    linarith only [hc1,h2,h3,show t^2 ≤ t by nlinarith]
  intro x hx z
  simp only [Pi.add_apply]
  by_cases hn : |x| ≤ (m:ℝ)/8 ∧ |z| ≤ (m:ℝ)/2
  · exact ((p.inside_loss hc he hf ht hs ht' hx hn.1 hn.2).trans
      (le_add_of_nonneg_right (mul_nonneg h0 (p.source_tail_nn _ _)))).trans
        (le_add_of_nonneg_right (mul_nonneg h0 (noise_tail_nn _ _ _)))
  rw [add_assoc,← mul_add]
  exact (p.outside_loss hn hu hd r).trans (le_add_of_nonneg_left
    (p.center_nn _ (Nat.cast_nonneg _) ht _))
end Wits.Gaussian.Parameters

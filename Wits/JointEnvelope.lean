/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Strictness
public import Wits.Actions

@[expose] public section
open MeasureTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Actions
set_option maxHeartbeats 550000

def envelope (B : ℝ) (w : ℝ × ℝ) :=
  major B w.1 + ((4+2*B)*(2*major B w.1 + 2*w.2^2)+(2*B+B^2))

theorem envelope_bound {B : ℝ} (hb : 0 ≤ B) {U d : ℝ → ℝ}
    (hu : ∀ x, |U x| ≤ 2*|x|+B) (hd : ∀ y, |d y| ≤ 2*|y|+B) (w : ℝ × ℝ) :
    (U w.1)^2 + (d (U w.1+w.2))^2 ≤ envelope B w := by
  have hu' := major_bound hb (hu w.1)
  have h : (U w.1+w.2)^2 ≤ 2*major B w.1 + 2*w.2^2 := by
    nlinarith [sq_nonneg (U w.1-w.2)]
  exact add_le_add hu' ((major_bound hb (hd (U w.1+w.2))).trans
    (add_le_add (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4+2*B)) le_rfl))

variable (p : Parameters)
theorem envelope_integrable (B : ℝ) : Integrable (envelope B) (p.source.prod noise) := by
  have hx : Integrable (fun w : ℝ × ℝ => w.1^2) (p.source.prod noise) := by
    have hv : Integrable (fun x : ℝ => x^2) ((p.source.prod noise).map Prod.fst) := by
      simpa using p.source_moment.1
    exact hv.comp_measurable measurable_fst
  have hz : Integrable (fun w : ℝ × ℝ => w.2^2) (p.source.prod noise) := by
    have hv : Integrable (fun z : ℝ => z^2) ((p.source.prod noise).map Prod.snd) := by
      simpa [noise] using unit_second.1
    exact hv.comp_measurable measurable_snd
  have hm : Integrable (fun w => major B w.1) (p.source.prod noise) :=
    (hx.const_mul (4+2*B)).add (integrable_const _)
  exact hm.add ((((hm.const_mul 2).add (hz.const_mul 2)).const_mul (4+2*B)).add
    (integrable_const _))

def mse (S h T d : ℝ → ℝ) := ∫ w, (S w.1-T w.1)^2+
  (h (S w.1+w.2)-d (T w.1+w.2))^2 ∂p.source.prod noise

theorem decoded_bound (r : Bits) (x : ℝ) : |p.T r x| ≤ 2*|x|+p.D :=
  growth p.family.hk (p.family.nn _ _) p.family.hd.le (p.family.at_signal (profile r) x)

theorem mse_limit {S h : ℕ → ℝ → ℝ} {r : Bits} {B : ℝ}
    (hb : 0 ≤ B) (hs : ∀ n x, |S n x| ≤ 2*|x|+B) (hd : ∀ n y, |h n y| ≤ 2*|y|+B)
    (hm : ∀ n, Measurable (S n)) (hm' : ∀ n, Measurable (h n))
    (ha : ∀ᵐ x ∂p.source, Tendsto (fun n => S n x) atTop (𝓝 (p.T r x)))
    (he : ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, |y| ≤ M → |h n y-p.d r y| < ε) :
    Tendsto (fun n => p.mse (S n) (h n) (p.T r) (p.d r)) atTop (𝓝 0) := by
  let C := max p.D (2*(p.σ+1))
  have hc : 0 ≤ C := le_trans (show 0 ≤ p.D from p.family.hd.le) (le_max_left _ _)
  have hu (x : ℝ) : |p.T r x| ≤ 2*|x|+C :=
    (p.decoded_bound r x).trans (by unfold C; gcongr; exact le_max_left _ _)
  have hv (y : ℝ) : |p.d r y| ≤ 2*|y|+C :=
    (trial_bound p.hs (profile r) y).trans (by unfold C; gcongr; exact le_max_right _ _)
  have hw : ∀ᵐ w ∂p.source.prod noise, Tendsto (fun n => S n w.1) atTop (𝓝 (p.T r w.1)) :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually ha
  refine joint_mse (Ω := ℝ × ℝ) (μ := p.source.prod noise) (d := h) (h := p.d r)
    (b := fun w => 2*(envelope B w+envelope C w)) (V := fun n w => S n w.1) (Z := Prod.snd) (T := fun w => p.T r w.1)
    (trial_cont p.σ (profile r)) hw he (fun n => (hm n).comp measurable_fst)
    ((p.decoded r).1.sig.comp measurable_fst) measurable_snd hm'
    (((p.envelope_integrable B).add (p.envelope_integrable C)).const_mul 2) ?_
  intro n
  filter_upwards with w
  linarith [envelope_bound hb (hs n) (hd n) w,envelope_bound hc hu hv w,
    sq_nonneg (S n w.1+p.T r w.1),sq_nonneg (h n (S n w.1+w.2)+p.d r (p.T r w.1+w.2))]
end Wits.Gaussian.Parameters

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RandomSeeds
public import Wits.FullSequence

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

def Signal (p : Parameters) (A : ℝ → ℝ) : Prop :=
  Measurable A ∧ Integrable (fun x => (A x)^2) p.source
def firstSq (p : Parameters) (A T : ℝ → ℝ) : ℝ :=
  ∫ x, (A x-T x)^2 ∂p.source
def noisePair (p : Parameters) := p.source.prod noise

theorem signal_sq {d : ℝ → ℝ} (ha : Admissible p.source A d) : Signal p A :=
  ⟨ha.sig,(signal_moment p.source_moment.1 ha).1⟩

theorem source_lift {f : ℝ → ℝ} (i : Integrable f p.source) :
    Integrable (fun w : ℝ × ℝ => f w.1) (p.source.prod noise) ∧
    (∫ w, f w.1 ∂p.source.prod noise) = ∫ x, f x ∂p.source := by
  have h : Integrable f ((p.source.prod noise).map Prod.fst) := by simpa using i
  have j : Integrable (fun w : ℝ × ℝ => f w.1) (p.source.prod noise) := h.comp_measurable measurable_fst
  exact ⟨j,by rw [integral_prod _ j];simp⟩

theorem first_int (ha : Signal p A) (ht : Signal p T) :
    Integrable (fun x => (A x-T x)^2) p.source := by
  apply ((ha.2.add ht.2).const_mul 2).mono'
    (((ha.1.sub ht.1).pow_const 2).aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.sub_apply,Pi.add_apply,Real.norm_eq_abs,abs_sq]
  linarith [sq_nonneg (A x+T x)]

theorem noise_int (p : Parameters) :
    Integrable (fun w => w.2^2) (p.source.prod noise) := by
  have h : Integrable (fun x : ℝ => x^2) ((p.source.prod noise).map Prod.snd) := by
    simpa [noise] using unit_second.1
  exact h.comp_measurable measurable_snd

theorem recv_growth {u v z : ℝ} (hd : |v| ≤ 2*|u+z|+b) :
    (u-v)^2 ≤ 40*(u^2+z^2+b^2) := by
  have hc := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hc
  have hm : (2*|u+z|+b)^2 ≤ 8*(u+z)^2+2*b^2 := by
    nlinarith only [sq_nonneg (2*|u+z|-b),sq_abs (u+z)]
  linarith [sq_nonneg (u+v),sq_nonneg (u-z),sq_nonneg u,sq_nonneg z,sq_nonneg b]

theorem cross_admissible (ha : Signal p A) (hm : Measurable h)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) : Admissible p.source A h := by
  have h1 := ha.1
  refine ⟨h1,hm,first_int ha ⟨measurable_id,p.source_moment.1⟩,?_⟩
  apply ((((source_lift ha.2).1.add (noise_int p)).add (integrable_const (b^2))).const_mul 40).mono'
    (by apply Measurable.aestronglyMeasurable; unfold squareErr;fun_prop)
  filter_upwards with w
  simp only [Pi.add_apply,squareErr,Real.norm_eq_abs,abs_sq]
  exact recv_growth (hh _)

theorem fit_ok (ha : Signal p A) : Admissible p.source A (p.fit A) := by
  have h0 := cross_admissible ha (measurable_const (a := (0 : ℝ))) (b := 0)
    (by intro y; simp)
  exact fitted_admissible p.source_moment.1 h0

def fixedPart (p : Parameters) (b : ℝ) (T : ℝ → ℝ) (w : ℝ × ℝ) :=
  2*p.k^2*(T w.1-w.1)^2+80*(T w.1)^2+40*(w.2^2+b^2)

theorem fixed_int (p : Parameters) (ht : Signal p T) (b : ℝ) :
    Integrable (fixedPart p b T) (p.source.prod noise) :=
  ((((source_lift (fit_ok ht).effort).1.const_mul (2*p.k^2)).add
    ((source_lift ht.2).1.const_mul 80)).add
      (((noise_int p).add (integrable_const (b^2))).const_mul 40))

theorem energy_upper (p : Parameters) (hh : ∀ y, |h y| ≤ 2*|y|+b) (A T : ℝ → ℝ) (w : ℝ × ℝ) :
    p.energy A h w ≤ fixedPart p b T w+(2*p.k^2+80)*(A w.1-T w.1)^2 := by
  unfold Parameters.energy squareErr fixedPart
  have h' : (A w.1-w.1)^2 ≤ 2*(T w.1-w.1)^2+2*(A w.1-T w.1)^2 := by
    linarith [sq_nonneg (A w.1-2*T w.1+w.1)]
  have h2 : (A w.1)^2 ≤ 2*(T w.1)^2+2*(A w.1-T w.1)^2 := by
    linarith [sq_nonneg (A w.1-2*T w.1)]
  linarith only [h2,recv_growth (u := A w.1) (z := w.2) (hh _),
    mul_le_mul_of_nonneg_left h' p.Kpos.le]

end Wits.Gaussian.V11

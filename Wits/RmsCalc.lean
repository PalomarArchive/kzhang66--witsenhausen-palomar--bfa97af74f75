/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.NoisePath
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section
/- L² estimates including the degenerate case of zero error. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Transfer
open Reference
set_option maxHeartbeats 1200000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V D : Ω → ℝ} {F : Ω × ℝ → ℝ} {g : ℝ → ℝ}

variable {α : Type} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ} {a b : ℝ}
theorem cs (fi : Integrable (fun x => f x ^2) ν) (gi : Integrable (fun x => g x ^2) ν)
    (fm : Measurable f) (gm : Measurable g) :
    Integrable (fun x => f x*g x) ν ∧
    (∫ x, f x*g x ∂ν)^2 ≤ (∫ x, f x ^2 ∂ν)*(∫ x, g x ^2 ∂ν) := by
  have fg : Integrable (fun x => f x*g x) ν := by
    apply (fi.add gi).mono' (fm.mul gm).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,Pi.add_apply,Pi.mul_apply]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (f x + g x)],by nlinarith [sq_nonneg (f x - g x)]⟩
  refine ⟨fg,?_⟩
  have h : ∀ t : ℝ, 0 ≤ (∫ x, f x^2 ∂ν)*(t*t)+(2*∫ x, f x*g x ∂ν)*t+(∫ x, g x^2 ∂ν) := by
    intro t
    rw [mul_assoc (2:ℝ),← integral_mul_const,← integral_mul_const,← integral_const_mul]
    have hi : Integrable (fun x => f x^2*(t*t)+2*(f x*g x*t)) ν :=
      (fi.mul_const _).add ((fg.mul_const _).const_mul _)
    rw [← integral_add (fi.mul_const _) ((fg.mul_const _).const_mul _),← integral_add hi gi]
    exact integral_nonneg fun x => by simp only [Pi.zero_apply];linarith only [sq_nonneg (t*f x+g x)]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith

theorem badd (hf : Bound ν f a) (hg : Bound ν g b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Bound ν (fun x => f x + g x) (a+b) := by
  obtain ⟨hi,he⟩ := cs hf.int hg.int hf.meas hg.meas
  have hm := he.trans (mul_le_mul hf.sq hg.sq (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
  have hl : (∫ x, f x*g x ∂ν) ≤ a*b := by nlinarith [mul_nonneg ha hb]
  have eq : (fun x => (f x+g x)^2) = fun x => (f x)^2+g x^2+2*(f x*g x) := by ext;ring
  have hj : Integrable (fun x => f x^2+g x^2) ν := hf.int.add hg.int
  refine ⟨hf.meas.add hg.meas,by rw [eq];exact hj.add (hi.const_mul 2),?_⟩
  change (∫ x, (f x+g x)^2 ∂ν) ≤ _
  rw [eq,integral_add hj (hi.const_mul _),integral_add hf.int hg.int, integral_const_mul]
  linarith [hf.sq,hg.sq]
theorem bneg (hf : Bound ν f a) : Bound ν (fun x => -f x) a :=
  ⟨hf.meas.neg, by simpa only [neg_sq] using hf.int,by simpa only [neg_sq] using hf.sq⟩
theorem bsub (hf : Bound ν f a) (hg : Bound ν g b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Bound ν (fun x => f x - g x) (a+b) := by
  simpa only [sub_eq_add_neg] using badd hf (bneg hg) ha hb

theorem cmul (fm : Measurable f) (gm : Measurable g)
    (fi : Integrable (fun x => f x^4) ν) (gi : Integrable (fun x => g x^4) ν)
    (h : (∫ x, f x^4 ∂ν)*(∫ x, g x^4 ∂ν) ≤ a^4) :
    Bound ν (fun x => f x*g x) a := by
  have e (v : ℝ) : (v^2)^2 = v^4 := by ring
  obtain ⟨hi,he⟩ := cs (f := fun x => f x^2) (g := fun x => g x^2)
    (by simpa only [e] using fi) (by simpa only [e] using gi) (fm.pow_const 2) (gm.pow_const 2)
  simp only [e] at he
  refine ⟨fm.mul gm,by simp only [mul_pow];exact hi,?_⟩
  simp only [mul_pow]
  nlinarith only [he.trans h,sq_nonneg (a^2),sq_nonneg ((∫ x, f x^2*g x^2 ∂ν)-a^2),
    integral_nonneg (μ := ν) (fun x => mul_nonneg (sq_nonneg (f x)) (sq_nonneg (g x)))]
theorem fmoment (μ : Measure Ω) [IsFiniteMeasure μ] (n : ℕ)
    (hi : Integrable (fun x => D x ^ n) μ) :
    Integrable (fun p : Ω × ℝ => D p.1^n) (μ.prod noise) ∧
    (∫ p : Ω × ℝ, D p.1^n ∂μ.prod noise) = ∫ x, D x^n ∂μ := by
  have h : Integrable (fun p : Ω × ℝ => D p.1^n) (μ.prod noise) := by
    simpa using hi.mul_prod (integrable_const (μ := noise) (1:ℝ))
  exact ⟨h,by rw [integral_prod _ h];simp⟩
theorem int_pow {B : ℝ} (hd : Measurable D) (hb : ∀ᵐ x ∂μ, |D x| ≤ B) (n : ℕ) :
    Integrable (fun x => D x^n) μ := by
  apply (integrable_const (B^n)).mono' (hd.pow_const n).aestronglyMeasurable
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hx _
end Wits.Gaussian.Transfer

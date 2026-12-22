/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Variation

@[expose] public section
/- Local-to-global numerical conclusions are implications. The interval
   estimates for j and the moving cells are explicit hypotheses. -/
open Set
noncomputable section
namespace Wits.Fine
open Variation
set_option maxHeartbeats 1200000
def η : ℝ := 1.34e-15
def ζ : ℝ := 0.18e-15
def a : ℝ := 13.3*η+1.04*ζ
def b : ℝ := 5*η
def a' : ℝ := 12.56*η+1.02*ζ

def central (t V W : ℝ) :=
  1e-7*t^2-5e-18*t+0.042*V^2+0.04*W^2-0.043*V*W-a*V-b*W
def sharp (t V W : ℝ) :=
  1.045e-7*t^2-2e-21*t+0.0529*V^2+0.04*W^2-0.0417*V*W-a'*V-b*W

theorem from_variations {j L F : ℝ → ℝ} {d s V W : ℝ}
    (hj : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ j (d+t*(s-d)) ∧
      DifferentiableAt ℝ (deriv j) (d+t*(s-d)) ∧ 2e-7 ≤ deriv (deriv j) (d+t*(s-d)))
    (he : |deriv j d| ≤ 5e-18)
    (hl : 0.042*V^2-a*V ≤ L 1-L 0) (hp : -(b+0.043*V)*W ≤ deriv F 0)
    (hc : Curvature F (0.08*W^2)) (h0 : L 0 = j s) (h1 : F 0 = L 1) :
    j d + central |s-d| V W ≤ F 1 := by
  unfold central
  linarith [phase hj he,segment hc]

theorem scalar_relaxations :
    (0.0529:ℝ) < 0.0535/1.01 ∧
    2*Real.sqrt (0.000430/0.99) < 0.0417 ∧
    5*Real.sqrt (6.24/0.99) < 12.56 ∧
    1.01/Real.sqrt 0.99 < 1.02 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.000430/0.99)
  have g := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6.24/0.99)
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.99)
  refine ⟨by norm_num,?_,?_,?_⟩
  · nlinarith [sq_nonneg (Real.sqrt (0.000430/0.99)-0.02085)]
  · nlinarith [sq_nonneg (Real.sqrt (6.24/0.99)-2.512)]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 0.99]

theorem from_tighter_variations {j L F : ℝ → ℝ} {d s V W V₀ q g z : ℝ}
    (hj : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ j (d+t*(s-d)) ∧
      DifferentiableAt ℝ (deriv j) (d+t*(s-d)) ∧ 2.09e-7 ≤ deriv (deriv j) (d+t*(s-d)))
    (he : |deriv j d| ≤ 2e-21)
    (hv : 0 ≤ V) (hw : 0 ≤ W) (hu : V^2 ≤ 1.01*V₀^2) (hl : 0.99*V₀^2 ≤ V^2)
    (hq : q^2 ≤ 6.24*V₀^2) (hg : g^2 ≤ 0.000430*V₀^2) (hz : z^2 ≤ 1.01^2*V₀^2)
    (hc : 0.0535*V₀^2-5*η*q-ζ*z ≤ L 1-L 0)
    (hp : -(5*η+2*g)*W ≤ deriv F 0) (hf : Curvature F (0.08*W^2))
    (h0 : L 0 = j s) (h1 : F 0 = L 1) :
    j d+sharp |s-d| V W ≤ F 1 := by
  have hq' : 5*q ≤ 12.56*V := le_of_sq_le_sq (by linarith [sq_nonneg V]) (by positivity)
  have hg' : 2*g ≤ 0.0417*V := le_of_sq_le_sq (by linarith [sq_nonneg V]) (by positivity)
  have hz' : z ≤ 1.02*V := le_of_sq_le_sq (by linarith [sq_nonneg V]) (by positivity)
  have hm := mul_le_mul_of_nonneg_right hg' hw
  unfold sharp a' b
  unfold η ζ at *
  linarith [phase hj he,segment hf,sq_nonneg V₀]

theorem coarse_psd (V W : ℝ) :
    0.019*(V^2+W^2) ≤ 0.042*V^2+0.04*W^2-0.043*V*W := by
  linarith [sq_nonneg (V-0.94*W),sq_nonneg V,sq_nonneg W,sq_nonneg (V-W)]

theorem fine_psd (V W : ℝ) :
    0.024*(V^2+W^2) ≤ 0.0529*V^2+0.04*W^2-0.0417*V*W := by
  linarith [sq_nonneg (V-0.75*W),sq_nonneg V,sq_nonneg W]

theorem shift_size :
    (a/0.038)^2+(b/0.038)^2 < (5.1e-13)^2 := by norm_num [a,b,η,ζ]

theorem coarse_shift (t V W : ℝ) :
    1e-7*t^2-5e-18*t-(a^2+b^2)/0.076 +
      0.019*((V-a/0.038)^2+(W-b/0.038)^2) ≤ central t V W := by
  unfold central
  have h := coarse_psd V W
  ring_nf at h ⊢
  linarith

theorem central_debit {I D j t V W : ℝ} (hc : j + central t V W ≤ D)
    (hr : I-j < 4.32112013e-23) :
    I-4.32162e-23+0.019*((V-a/0.038)^2+(W-b/0.038)^2) < D := by
  have he := coarse_shift t V W
  have ha : (a^2+b^2)/0.076 < 4.859e-27 := by norm_num [a,b,η,ζ]
  linarith [sq_nonneg (t-2.5e-11)]

def det : ℝ := 0.0529*0.04-0.02085^2
def dx : ℝ := (0.04*a'+0.02085*b)/(2*det)
def dy : ℝ := (0.02085*a'+0.0529*b)/(2*det)
def debit : ℝ := (2e-21)^2/4.18e-7+
  (0.04*a'^2+0.0417*a'*b+0.0529*b^2)/(4*det)

theorem exact_square (t V W : ℝ) :
    sharp t V W + debit =
      1.045e-7*(t-2e-21/(2*1.045e-7))^2+0.0529*(V-dx)^2+
      0.04*(W-dy)^2-0.0417*(V-dx)*(W-dy) := by
  unfold sharp debit dx dy det
  ring

theorem exact_debit : debit < 2.782e-27 := by norm_num [debit,det,a',b,η,ζ]

theorem cor_S13_2 {D j t V W : ℝ} (hc : j+sharp t V W ≤ D) :
    j-2.782e-27 ≤ D := by
  have he := fine_psd (V-dx) (W-dy)
  linarith [exact_square t V W,exact_debit,sq_nonneg (t-2e-21/(2*1.045e-7)),
    sq_nonneg (V-dx),sq_nonneg (W-dy)]

end Wits.Fine

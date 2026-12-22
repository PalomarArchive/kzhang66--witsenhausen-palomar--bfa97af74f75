/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideStrip

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {g : Set ℝ} {e : ℝ → ℝ} {c L ρ σ : ℝ} {i j : ℕ}

theorem fiber (hw : 0 < w) (c x : ℝ) (F : ℝ × ℝ → ℝ) (g : Set ℝ) (e : ℝ → ℝ) :
    (∫ y, strip F g e w c (x,y)) =
    w*(bell (x+c)*g.indicator (fun u => F (u,e u)) (x+c)) := by
  by_cases hx : x+c ∈ g
  · let D := Icc (e (x+c)-w/2) (e (x+c)+w/2)
    have h : (fun y => strip F g e w c (x,y)) =
        D.indicator (fun _ => bell (x+c)*F (x+c,e (x+c))) := by
      ext y
      have he : band g e w c (x,y) ↔ y ∈ D := by
        simp only [band,hx,true_and,abs_le,D,mem_Icc]
        constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
      simp only [strip,indicator,mem_setOf_eq,he]
    rw [h,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith),indicator_of_mem hx]
    ring
  have h : (fun y => strip F g e w c (x,y)) = (fun _ => (0:ℝ)) :=
    funext fun y => indicator_of_notMem (show (x,y) ∉ {q | band g e w c q}
      from fun h => hx h.1) _
  rw [h,indicator_of_notMem hx,mul_zero,mul_zero,integral_zero]

theorem sheet_mass (hg : MeasurableSet g) (hw : 0 < w)
    (hi : Integrable (strip F g e w c) plane) :
    (∫ q, strip F g e w c q ∂plane) = w * ∫ x in g, F (x,e x) ∂noise := by
  unfold plane at *
  rw [integral_prod _ hi]
  simp_rw [fiber hw]
  rw [integral_const_mul,integral_add_right_eq_self (fun x =>
    bell x*g.indicator (fun u => F (u,e u)) x) c,← integral_indicator hg,
    noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul,bell]
end Wits.Gaussian.Wide

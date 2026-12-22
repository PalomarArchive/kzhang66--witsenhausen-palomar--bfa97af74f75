/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Rigidity
public import Wits.StageUpper

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

open scoped NNReal

def shrink (v : ℝ) := v/(1+v)

theorem reflection_kernel (v : ℝ≥0) (hv : v ≠ 0) (x y : ℝ) :
    let c := shrink v * y
    gaussianPDFReal 0 v (2*c-x) * W y (2*c-x) = gaussianPDFReal 0 v x * W y x := by
  dsimp only [shrink]
  have h1 : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  have h2 : 0 < 1+(v:ℝ) := by positivity
  unfold gaussianPDFReal W
  simp only [mul_assoc,← Real.exp_add]
  congr 2
  field_simp
  ring

theorem normal_posterior (v : ℝ≥0) (hv : v ≠ 0) (y : ℝ) :
    post (gaussianReal 0 v) y = shrink v * y := by
  let c := shrink v * y
  let f := fun x => gaussianPDFReal 0 v x * (x*W y x - c*W y x)
  have he : ∫ x, f x = 0 := by
    have hh := integral_sub_left_eq_self f volume (2*c)
    have hu (x) : f (2*c-x) = -f x := by
      have h0 : gaussianPDFReal 0 v (2*c-x)*W y (2*c-x) =
          gaussianPDFReal 0 v x*W y x := reflection_kernel v hv x y
      unfold f
      linarith only [congrArg (fun t : ℝ => t*(c-x)) h0]
    simp_rw [hu] at hh
    rw [integral_neg] at hh
    linarith
  unfold post
  apply (div_eq_iff (Zpos _ _).ne').mpr
  change M _ _ = c*Z _ _
  unfold M Z
  apply sub_eq_zero.mp
  rw [← integral_const_mul,← integral_sub (Mint _ _) ((Zint _ _).const_mul c),
    integral_gaussianReal_eq_integral_smul hv]
  exact he

theorem linear_posterior (p : Parameters) (ha : 0 < a) :
    p.fit (fun x => a*x) = fun y => shrink (a^2*p.σ^2)*y := by
  unfold fit source
  rw [gaussianReal_map_const_mul,mul_zero]
  have hv : (⟨a^2,sq_nonneg _⟩:ℝ≥0)*(⟨p.σ^2,sq_nonneg _⟩:ℝ≥0) ≠ 0 := by
    apply mul_ne_zero _ p.Vpos
    intro he
    have hz : a^2 = 0 := congrArg (fun r : ℝ≥0 => (r:ℝ)) he
    exact (sq_pos_of_pos ha).ne' hz
  funext y
  exact normal_posterior _ hv y

end Wits.Gaussian.V11

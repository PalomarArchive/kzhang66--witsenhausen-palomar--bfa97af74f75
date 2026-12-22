/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseArea
public import Wits.V13InverseMoment
public import Wits.V13InverseSharp

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Inverse
open Central Refit Knots
variable {u v d w f₀ q r : ℝ} {f : ℝ → ℝ}

namespace Cell
variable (C : Cell p A B a b)
include C

theorem area_bound (hf : Continuous f) (hw : ∀ x ∈ domain p A a b, f x ≤ w)
    (hw' : 0 ≤ w) (hq : 0 ≤ q)
    (hh : ∀ v ∈ Icc a b, |deriv (deriv (coord p A)) v| ≤ q) (hv : v ∈ Icc a b) :
    area p A a b f v ≤ w*((q*(b-a)^2/8)^2/2) := by
  let X := coord p A v
  let Y := approx p A a b v
  have hc : Continuous (fun x => |x-X|) := by fun_prop
  have he : |Y-X| ≤ q*(b-a)^2/8 := eighth (analytic C.h) C.ab hq hh hv
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  calc
    _ ≤ ∫ x in band X Y, w*|x-X| := by
      apply setIntegral_mono_on
        ((hf.mul hc).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((continuous_const.mul hc).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc
      exact fun x hx => mul_le_mul_of_nonneg_right (hw x (C.inside hv hx)) (abs_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul,band_mass]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs (by norm_num)) hw'

theorem inverse_cell (hf : Continuous f) (hw : ∀ x ∈ domain p A a b, f x ≤ w)
    (hw' : 0 ≤ w) (hq : 0 ≤ q) (hh : ∀ v ∈ Icc a b, |deriv (deriv (coord p A)) v| ≤ q) :
    (∫ x in domain p A a b, f x*loss p A B a b x) =
       2*p.k^2*(∫ v in Icc a b, area p A a b f v) ∧
    (∫ x in domain p A a b, f x*loss p A B a b x) ≤ p.k^2/64*w*q^2*(b-a)^5 := by
  refine ⟨C.area_identity hf,?_⟩
  rw [C.area_identity hf]
  have hs := setIntegral_mono_on (C.area_int hf)
    (continuous_const (y := w*((q*(b-a)^2/8)^2/2))).integrableOn_Icc
    measurableSet_Icc (fun _ hv => C.area_bound hf hw hw' hq hh hv)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le C.ab.le] at hs
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*p.k^2)).trans_eq (by ring)
end Cell
end Inverse

end Wits.Gaussian.V13

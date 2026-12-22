/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseSupport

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

def loss (p : Parameters) (A B : ℝ → ℝ) (a b x : ℝ) :=
  bill p A x (target p A a b x)-bill p A x (B x)
def area (p : Parameters) (A : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) (v : ℝ) :=
  ∫ x in band (coord p A v) (approx p A a b v), f x * |x-coord p A v|

namespace Cell
variable (C : Cell p A B a b)
include C

theorem horizontal (f : ℝ → ℝ) (hx : x ∈ domain p A a b) :
    f x*loss p A B a b x = 2*p.k^2*(∫ v in Icc a b, flow p A B a b f (x,v)) := by
  have hm : target p A a b x ∈ Icc a b := secant_mem C.inc C.ab hx
  have hd := (on_piece C.h (C.occ hm)).2
  unfold flow loss Knots.bill
  dsimp only
  rw [C.h.point_loss,hd,zero_add,integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hv => C.off hx hv)]
  ring

theorem across (f : ℝ → ℝ) (hv : v ∈ Icc a b) :
    (∫ x in domain p A a b, flow p A B a b f (x,v)) = area p A a b f v := by
  unfold flow area
  rw [vertical C.h C.ab C.inc (C.occ hv),setIntegral_indicator (show MeasurableSet (band (coord p A v) (approx p A a b v)) from measurableSet_Ioc),
    inter_eq_self_of_subset_right (C.inside hv)]

theorem area_int (hf : Continuous f) : IntegrableOn (area p A a b f) (Icc a b) volume := by
  apply (rectangle C.h a b hf).integral_prod_right.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  exact C.across f hv

theorem area_identity (hf : Continuous f) :
    (∫ x in domain p A a b, f x*loss p A B a b x) =
      2*p.k^2*(∫ v in Icc a b, area p A a b f v) := by
  have he : (∫ x in domain p A a b, f x*loss p A B a b x) =
      ∫ x in domain p A a b, 2*p.k^2*(∫ v in Icc a b, flow p A B a b f (x,v)) :=
    setIntegral_congr_fun measurableSet_Icc (fun _ hx => C.horizontal f hx)
  rw [he,integral_const_mul,integral_integral_swap (f := fun x v => flow p A B a b f (x,v))
    (rectangle C.h a b hf)]
  exact congrArg (fun z => 2*p.k^2*z)
    (setIntegral_congr_fun measurableSet_Icc (fun _ hv => C.across f hv))
end Cell
end Inverse

end Wits.Gaussian.V13

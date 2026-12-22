/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseStrict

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

theorem gaussian_cell (h : Response p A B) (hab : a < b) (ho : Icc a b ⊆ closure (range B)) :
    let w := sSup (dens p '' domain p A a b)
    let q := sSup ((fun v => |deriv (deriv (coord p A)) v|) '' Icc a b)
    StrictMono (target p A a b) ∧
    (∀ v, target p A a b (approx p A a b v) = v) ∧
    (∀ v ∈ Icc a b, |approx p A a b v-coord p A v| ≤ q*(b-a)^2/8) ∧
    (∫ x in domain p A a b, dens p x*loss p A B a b x) =
       2*p.k^2*(∫ v in Icc a b, area p A a b (dens p) v) ∧
    (∫ x in domain p A a b, dens p x*loss p A B a b x) ≤ p.k^2/64*w*q^2*(b-a)^5 := by
  intro w q
  have C := occupied h hab ho
  have hc : Continuous (dens p) := by unfold dens gaussianPDFReal;fun_prop
  have hh : Continuous (fun v => |deriv (deriv (coord p A)) v|) :=
    (continuous_iff_continuousAt.mpr fun v => (analytic h v).deriv.deriv.continuousAt).abs
  have hw : ∀ x ∈ domain p A a b, dens p x ≤ w :=
    fun _ hx => le_csSup (isCompact_Icc.image hc).bddAbove (mem_image_of_mem _ hx)
  have hq : ∀ v ∈ Icc a b, |deriv (deriv (coord p A)) v| ≤ q :=
    fun _ hv => le_csSup (isCompact_Icc.image hh).bddAbove (mem_image_of_mem _ hv)
  have hq' : 0 ≤ q := (abs_nonneg _).trans (hq a (left_mem_Icc.mpr hab.le))
  have hw' : 0 ≤ w := (Stage.dens_nn p _).trans (hw _ (left_mem_Icc.mpr C.inc.le))
  exact ⟨strict_secant C.inc hab,secant_inverse hab C.inc,
    fun _ hv => eighth (analytic h) hab hq' hq hv,C.inverse_cell hc hw hw' hq' hq⟩
end Inverse

end Wits.Gaussian.V13

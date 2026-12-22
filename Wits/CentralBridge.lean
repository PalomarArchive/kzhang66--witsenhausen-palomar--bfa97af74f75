/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CentralAggregate
public import Wits.Separation

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Central
open Parameters
set_option maxHeartbeats 2300000
open Dual
/- Integrate twice by parts using the derivative of a single auxiliary
   function. Its boundary terms have the right sign even if E < 0. -/
theorem one_gap {G E D Y V : ℝ → ℝ} {l w g : ℝ}
    (hl : E l ≤ 0) (hw : E w ≤ 0) (hlw : l < w) (hsize : w-l ≤ g)
    (hg : ∀ x, HasDerivAt G (E x-0.175*g^2*V x) x)
    (he : ∀ x, HasDerivAt E (D x) x) (hd : ∀ x, HasDerivAt D (Y x) x)
    (hv : ∀ x, 0 ≤ V x) (hy : ∀ x, -1.4*V x ≤ Y x) : G w ≤ G l := by
  let P := fun x => (x-l)*(w-x)/2
  let J := fun x => (l+w)/2-x
  let F := fun x => G x - P x * D x + J x * E x
  have hp (x) : HasDerivAt P (J x) x := by
    unfold P J
    convert (((hasDerivAt_id' x).sub_const l).mul ((hasDerivAt_id' x).const_sub w)).div_const 2 using 1
    ring
  have hj (x) : HasDerivAt J (-1) x := (hasDerivAt_id' x).const_sub _
  have hf (x) : HasDerivAt F (-P x*Y x-0.175*g^2*V x) x := by
    unfold F
    convert ((hg x).sub ((hp x).mul (hd x))).add ((hj x).mul (he x)) using 1
    ring
  have ha : AntitoneOn F (Icc l w) := by
    have hdf : Differentiable ℝ F := fun x => (hf x).differentiableAt
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hdf.continuous.continuousOn hdf.differentiableOn
    intro x hx
    obtain ⟨hx1,hx2⟩ := (show x ∈ Icc l w from interior_subset hx)
    rw [(hf x).deriv,sub_nonpos]
    apply (gap_kernel (hv x) (hy x) hx1 hx2).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hlw.le) hsize 2) (by norm_num)) (hv x)
  have hh := ha ⟨le_rfl,hlw.le⟩ ⟨hlw.le,le_rfl⟩ hlw.le
  simp only [F,P,J,sub_self,zero_mul,mul_zero,zero_div,sub_zero] at hh
  linarith only [hh,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlw.le) hl,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlw.le) hw]

theorem all_gaps {μ : Measure ℝ} {a b g : ℝ} {G E D Y V : ℝ → ℝ}
    (hab : a < b) (ha : supports μ a) (hb : supports μ b)
    (hs : ∀ x ∈ Icc a b, supports μ x → E x ≤ 0)
    (hsize : ∀ l w, a ≤ l → w ≤ b → boundedGap μ l w → w-l ≤ g)
    (hg : ∀ x, HasDerivAt G (E x-0.175*g^2*V x) x)
    (he : ∀ x, HasDerivAt E (D x) x) (hd : ∀ x, HasDerivAt D (Y x) x)
    (hv : ∀ x, 0 ≤ V x) (hy : ∀ x, -1.4*V x ≤ Y x) : G b ≤ G a := by
  apply aggregate hab ha hb (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt)
  · intro x hx hx'
    exact ⟨_,sub_nonpos.mpr ((hs x hx hx').trans (by have := hv x;positivity)),hg x⟩
  intro l w hl hw ht
  exact one_gap (hs l ⟨hl,ht.1.le.trans hw⟩ ht.2.1)
    (hs w ⟨hl.trans ht.1.le,hw⟩ ht.2.2.1) ht.1 (hsize l w hl hw ht) hg he hd hv hy

end Wits.Gaussian.Central

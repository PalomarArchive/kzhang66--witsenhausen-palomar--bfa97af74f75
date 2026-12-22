/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13DesignSquare

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Design
open Spline
variable {ℓ u v d w α β q r γ : ℝ} {f h : ℝ → ℝ}

def tangent (w x α : ℝ) := 5*w^4*x-4*w^5*α
theorem tangent_identity (w x α : ℝ) :
    x^5 - tangent w x α*α^4 =
      (x-w*α)^2 * (x^3+2*x^2*(w*α)+3*x*(w*α)^2+4*(w*α)^3) := by
  unfold tangent;ring
theorem tangent_le (hw : 0 ≤ w) (hx : 0 ≤ x) (ha : 0 < α) :
    tangent w x α ≤ x^5/α^4 := by
  rw [le_div_iff₀ (by positivity),←sub_nonneg,tangent_identity]
  positivity
theorem holder {ι : Type} (s : Finset ι) (d t : ι → ℝ) (hd : ∀ i ∈ s, 0 ≤ d i)
    (ht : ∀ i ∈ s, 0 < t i) (hs : 0 < ∑ i ∈ s, t i) :
    (∑ i ∈ s, d i)^5/(∑ i ∈ s, t i)^4 ≤ ∑ i ∈ s, (d i)^5/(t i)^4 := by
  let m := (∑ i ∈ s, d i)/(∑ i ∈ s, t i)
  have hm : 0 ≤ m := div_nonneg (Finset.sum_nonneg hd) hs.le
  apply le_trans _ (Finset.sum_le_sum fun i hi => tangent_le hm (hd i hi) (ht i hi))
  unfold tangent m
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  exact le_of_eq (by field_simp;ring)

def finiteCharge (x α d : ℝ) := 0 ≤ d ∧ x^5 ≤ d*α^4

theorem support (hw : 0 < w) (hx : 0 ≤ x) (ha : 0 ≤ α) (hd : finiteCharge x α d) :
    tangent w x α ≤ d ∧ (d = tangent w x α → x = w*α) := by
  rcases ha.eq_or_lt with h|h
  · subst α
    have h0 : x = 0 := by
      by_contra hn
      have hp : 0 < x^5 := pow_pos (lt_of_le_of_ne hx (Ne.symm hn)) _
      exact not_lt.mpr (by simpa using hd.2 : x^5 ≤ 0) hp
    simp [h0,tangent,hd.1]
  refine ⟨(tangent_le hw.le hx h).trans ((div_le_iff₀ (by positivity)).mpr hd.2),?_⟩
  intro he
  by_contra hn
  have hp := sub_nonpos.mpr hd.2
  rw [he,tangent_identity] at hp
  exact not_lt.mpr hp (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) (by positivity))

theorem cut_fraction (hw : 0 < w) (hx : x ∈ Icc 0 w) (ha : α ∈ Icc (0:ℝ) 1)
    (hd : finiteCharge x α d) (hr : finiteCharge (w-x) (1-α) r) :
    w^5 ≤ d+r ∧ (d+r ≤ w^5 → α = x/w) := by
  obtain ⟨h1,h2⟩ := support hw hx.1 ha.1 hd
  have h3 := (support hw (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ha.2) hr).1
  have he : tangent w x α + tangent w (w-x) (1-α) = w^5 := by unfold tangent;ring
  refine ⟨he.ge.trans (add_le_add h1 h3),?_⟩
  intro ht
  rw [eq_div_iff hw.ne']
  exact (mul_comm _ _).trans (h2 (by linarith)).symm
end Design

end Wits.Gaussian.V13

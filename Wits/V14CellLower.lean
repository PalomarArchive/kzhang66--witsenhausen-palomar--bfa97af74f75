/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14ShortCells

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search
variable {p : Parameters} {r s : Bits} {x u v A α : ℝ} {K : Set ℝ}
open V11
variable {q : ℕ → Bits} {U H : ℕ → ℝ → ℝ}
open V13.Design
variable {c b ε γ ℓ : ℝ} {f g T : ℝ → ℝ} {B : ℕ → ℝ → ℝ}

theorem integrate_cell (S : Regular ℓ f g T) (hA : 0 ≤ A) (hb : 0 ≤ b) (hγ : 0 < γ)
    (hh : (∀ z ∈ span ℓ, b ≤ T z) ∨ (∀ z ∈ span ℓ, T z ≤ -b))
    (hu : ∀ z ∈ span ℓ, |f z-f 0| ≤ γ/8) (hs : b^2*ℓ^4 ≤ γ^2)
    (u v c : ℝ) {F : ℝ → ℝ} (hi : Integrable F)
    (h : ∀ᵐ z ∂volume.restrict (span ℓ), A * V13.Design.trunc f γ u v z ≤ F (c+z)) :
    A * (b^2*ℓ^5/720) ≤ ∫ x in Icc (c-ℓ/2) (c+ℓ/2), F x := by
  have hc : ContinuousOn (V13.Design.trunc f γ u v) (span ℓ) :=
    (continuous_fst.min continuous_snd).comp_continuousOn
      (((S.fc.sub (continuousOn_const.add (continuousOn_const.mul continuousOn_id))).pow 2).prodMk
        continuousOn_const)
  have ht := mul_le_mul_of_nonneg_left (S.truncated_cell hb hγ hh hu hs u v) hA
  rw [intervalIntegral.integral_of_le S.order,← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul] at ht
  have hm := setIntegral_mono_ae_restrict
    ((hc.integrableOn_compact (μ := volume) isCompact_Icc).const_mul A)
    (hi.comp_add_left c).integrableOn h
  have he : (∫ z in span ℓ, F (c+z)) = ∫ x in Icc (c-ℓ/2) (c+ℓ/2), F x := by
    rw [V13.Design.span,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le S.order, intervalIntegral.integral_comp_add_left,
      neg_div, ← sub_eq_add_neg, intervalIntegral.integral_of_le (by linarith [S.pos]),
      integral_Icc_eq_integral_Ioc]
  exact ht.trans (hm.trans_eq he)

theorem curvature_transfer (hc : uniform_two B T K) (hb : 0 < b) (he : 0 < ε)
    (hh : (∀ x ∈ K, b ≤ deriv (deriv T) x) ∨
           (∀ x ∈ K, deriv (deriv T) x ≤ -b)) :
    ∀ᶠ n in atTop,
      (∀ x ∈ K, (1-ε)*b ≤ deriv (deriv (B n)) x) ∨
      (∀ x ∈ K, deriv (deriv (B n)) x ≤ -((1-ε)*b)) := by
  filter_upwards [hc (ε*b) (mul_pos he hb)] with n hn
  rcases hh with h|h
  · left;intro x hx
    linarith only [h x hx, (abs_lt.mp (hn x hx).2.2.2).1]
  · right;intro x hx
    linarith only [h x hx,(abs_lt.mp (hn x hx).2.2.2).2]

end Wits.Gaussian.V14

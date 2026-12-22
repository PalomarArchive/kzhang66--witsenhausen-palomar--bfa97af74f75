/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14PanelMass

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.Inverse
variable {p : Parameters} {q r x y t L M : ℝ} {g A B : ℝ → ℝ}
variable {z w u v : ℂ}
open V13.Refit
variable {a b d : ℝ}
open V13.Knots
open Central
variable {j : ℤ}
variable {l c e f : ℝ} {S T : ℝ → ℝ} {C D : Finset ℝ} {n m : ℕ}
open Function
open V11

theorem edge_bound (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    (hs : Panel (-cutoff m) (cutoff m)
      (rightLim B (-cutoff m)) (leftLim B (cutoff m)) S C) :
    (m:ℝ)^4 * (∫ x in tailset m, rowGap p A B S x ∂p.source) ≤
    ∫ x in tailset m, |x|^16*Pzero p q x ∂p.source := by
  rw [← integral_const_mul]
  apply integral_mono_ae (((gap_int h (hs.signal p)).1.const_mul _).integrableOn)
    (tail_moment p q).integrableOn
  filter_upwards [ae_restrict_mem (tailset_meas m)] with x hx
  have hu := panel_range h hm hs x
  have hr : cutoff m < |x| := hx
  have hc := constant_tail h hm (v := S x) (x := x) (by linarith only [hu,hr])
  exact (mul_le_mul_of_nonneg_left ((sub_le_self _ (bill_nn p A x (B x))).trans hc)
    (pow_nonneg (Nat.cast_nonneg _) _)).trans (point p q m hx)

theorem uniform_tail (p : Parameters) (q : ℝ) (m : ℕ) :
    (∫ x in tailset m, |x|^16*Pzero p q x ∂p.source) ≤
    ∫ x, |x|^16*Pzero p q x ∂p.source :=
  setIntegral_le_integral (tail_moment p q) (.of_forall fun x => by unfold Pzero; positivity)

theorem edge_vanishes (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    {S : ℕ → ℝ → ℝ} {C : ℕ → Finset ℝ}
    (hs : ∀ᶠ m in atTop, Panel (-cutoff m) (cutoff m)
      (rightLim B (-cutoff m)) (leftLim B (cutoff m)) (S m) (C m)) :
    Tendsto (fun m : ℕ => (m:ℝ)^4*(∫ x in tailset m, rowGap p A B (S m) x ∂p.source))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (vanishes p q) ?_
    (hs.mono fun _ he => edge_bound h hm he)
  exact .of_forall fun m => mul_nonneg (by positivity)
    (integral_nonneg fun x => sub_nonneg.mpr (h.opt x (S m x)))

theorem rescale_four {X Y : ℝ} (hn : 0 < n) (hm : (m:ℝ) ≤ 3*(n:ℝ))
    (hy : 0 ≤ Y) (hx : X ≤ Y/(n:ℝ)^4) :
    (m:ℝ)^4 * X ≤ 3^4*Y := by
  refine (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ (m:ℝ)^4)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 4)
    (by positivity : 0 ≤ Y/(n:ℝ)^4)).trans_eq ?_
  field_simp

end Wits.Gaussian.V14

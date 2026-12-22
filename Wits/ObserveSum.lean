/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObservePrice
public import Wits.ObserveSummation

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {p : Parameters} {S T h d : ℝ → ℝ}

theorem shell_pay (ht : T ∈ p.canonical) (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (S : ℝ → ℝ) : ∃ g : ℝ → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x : ℝ, n ≤ |x| → |x| < (n:ℝ)+1 →
      Central.dens p x*(t*bill (p.fit T) (S x) (T x) - coeff p*toll p T x (S x)) ≤ g x) ∧
      (∫ x, g x) ≤ scale p*t^2*(1/2:ℝ)^n := by
  let q := (n:ℝ)+2
  let w := Parameters.window T (n+1) (q^5*t)
  let a := t*localC p * (decay p*(1/2:ℝ)^n) / q^10
  have hp := localC_pos p
  have hq : 0 < q := by unfold q;positivity
  have hd := decay_nn p
  have ha : 0 ≤ a := by unfold a;positivity
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  have hw (x : ℝ) : 0 ≤ w x := Parameters.window_nn hm (by positivity) _ _
  have hi : Integrable w := Parameters.window_int hm (by positivity) _ _
  refine ⟨fun x => a*w x,hi.const_mul _,fun x => mul_nonneg ha (hw x),?_,?_⟩
  · intro x hx hy
    apply le_trans (mul_le_mul_of_nonneg_left (pay ht n ht0 ht1 hy (S x))
      (show 0 ≤ Central.dens p x from gaussianPDFReal_nonneg ..))
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hw x)
    change Central.dens p x * (t*localC p*q^5) ≤ a
    unfold a
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (shell_density p n x hx)
      (show 0 ≤ t*localC p by positivity))
    unfold q;exact le_of_eq (by ring)
  rw [integral_const_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (shell_area ht n ht0 ht1) ha)
  change a*(2*(q^5*t)*(H p*q^5)) ≤ _
  unfold a scale
  apply le_of_eq;field_simp

theorem fixed_price (ha : Admissible p.source S (p.fit T)) (ht : T ∈ p.canonical)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t*p.mse S (p.fit T) T (p.fit T) ≤
      coeff p * delta p S (p.fit T) + 2*scale p*t^2 := by
  obtain ⟨hi,he⟩ := bill_total ha ht
  obtain ⟨hj,hf⟩ := toll_total ha ht
  obtain ⟨hu,hv⟩ := Gain.to_density ((hi.const_mul t).sub (hj.const_mul (coeff p)))
  have hh := zone_mass hu (mul_nonneg (scale_nn p) (sq_nonneg t)) (fun n => shell_pay ht n ht0 ht1 S)
  rw [hv] at hh
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (hi.const_mul t) (hj.const_mul (coeff p)),integral_const_mul,
    integral_const_mul,he,hf] at hh
  linarith

end Wits.Gaussian.Observe

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Local
public import Wits.V11Distant

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V11.Field
open Parameters Transfer Stability
open Observe (budget budget_pos prior prior_budget decay decay_nn shell_density zone_mass bill err)
set_option maxHeartbeats 2300000
variable {p : Parameters} {S T h d : ℝ → ℝ}

theorem shell_area (ht : Control p h T) (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∫ x, Parameters.window T (n+1) ((n+2:ℝ)^5*t) x) ≤
      2*((n+2:ℝ)^5*t)*(H p*(n+2:ℝ)^5) := by
  have hm := mono_choice p.Kpos ht.opt
  apply Parameters.window_area hm (by positivity) (by positivity)
  intro x hx
  have hq : 1 ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hl : (n:ℝ)+2 ≤ (n+2:ℝ)^5 := le_self_pow₀ hq (by decide : 5 ≠ 0)
  have hi : (n+2:ℝ)^5*t ≤ (n+2:ℝ)^5 := mul_le_of_le_one_right (by positivity) ht1
  have he := le_mul_of_one_le_right (radpos p).le (one_le_pow₀ hq (n := 5))
  unfold H
  linarith only [ht.sig x,hx,hl,hi,he,(radpos p)]

def coeff (p : Parameters) := outer p + localC p/(2*p.k^2)
def scale (p : Parameters) := localC p * decay p * (2*H p)
theorem coeff_pos (p : Parameters) : 0 < coeff p := by
  have := localC_pos p;have := p.Kpos;unfold coeff outer;positivity
theorem scale_nn (p : Parameters) : 0 ≤ scale p := by
  have hp : 0 < H p := by linarith [H_min p]
  have := localC_pos p;have := decay_nn p;unfold scale;positivity

theorem pay (ht : Control p h T) (n : ℕ) {t x : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hx : |x| < (n:ℝ)+1) (u : ℝ) :
    t*bill (h) u (T x) - coeff p * toll p h T x u ≤
    t*localC p*(n+2:ℝ)^5 * Parameters.window T (n+1) ((n+2:ℝ)^5*t) x := by
  have hm := mono_choice p.Kpos ht.opt
  have hp := localC_pos p
  have hk := p.Kpos
  have hd : 0 < outer p := by unfold outer;positivity
  have hn := toll_nn ht x u
  by_cases hu : H p*(1+|x|) < |u|
  · apply le_trans _ (mul_nonneg (by positivity)
      (Parameters.window_nn hm (by positivity) _ _))
    rw [sub_nonpos]
    apply le_trans (mul_le_mul_of_nonneg_left (far_bill ht hu) ht0.le)
    apply le_trans (mul_le_of_le_one_left (by positivity) ht1)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn
  let q := (n:ℝ)+2
  have hq : 0 < q := by unfold q;positivity
  have hx' : 1+|x| ≤ q := by unfold q;linarith
  have hs := shift_bound p.Kpos (by positivity : 0 < q^5*t) ht.opt x u
  have h1 : |u-T x| ≤ Parameters.window T (n+1) (q^5*t) x + toll p h T x u/(2*p.k^2*(q^5*t)) := by
    rw [Parameters.window,indicator_of_mem
      (show x ∈ Icc (-((n:ℝ)+1)) (n+1) from abs_le.mp hx.le)]
    exact hs
  have h2 := mul_le_mul_of_nonneg_left ((near_bill ht hx' (le_of_not_gt hu)).trans
    (mul_le_mul_of_nonneg_left h1 (by positivity))) ht0.le
  have he : t*(localC p*q^5*(toll p h T x u/(2*p.k^2*(q^5*t)))) =
      localC p/(2*p.k^2)*toll p h T x u := by field_simp
  rw [mul_add (localC p*q^5),mul_add t,he] at h2
  change _ ≤ t*localC p*q^5 * Parameters.window T (n+1) (q^5*t) x
  unfold coeff
  linarith only [h2,mul_nonneg hd.le hn]

theorem shell_pay (ht : Control p h T) (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (S : ℝ → ℝ) : ∃ g : ℝ → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x : ℝ, n ≤ |x| → |x| < (n:ℝ)+1 →
      Central.dens p x*(t*bill (h) (S x) (T x) - coeff p*toll p h T x (S x)) ≤ g x) ∧
      (∫ x, g x) ≤ scale p*t^2*(1/2:ℝ)^n := by
  let q := (n:ℝ)+2
  let w := Parameters.window T (n+1) (q^5*t)
  let a := t*localC p * (decay p*(1/2:ℝ)^n) / q^10
  have hp := localC_pos p
  have hq : 0 < q := by unfold q;positivity
  have hd := decay_nn p
  have ha : 0 ≤ a := by unfold a;positivity
  have hm := mono_choice p.Kpos ht.opt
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

theorem fixed_price (ha : Admissible p.source S (h)) (ht : Control p h T)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t*p.mse S (h) T (h) ≤
      coeff p * (p.cost S h-p.cost T h) + 2*scale p*t^2 := by
  obtain ⟨hi,he⟩ := bill_total ha ht
  obtain ⟨hj,hf⟩ := toll_total ha ht
  obtain ⟨hu,hv⟩ := Gain.to_density ((hi.const_mul t).sub (hj.const_mul (coeff p)))
  have hh := zone_mass hu (mul_nonneg (scale_nn p) (sq_nonneg t)) (fun n => shell_pay ht n ht0 ht1 S)
  rw [hv] at hh
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (hi.const_mul t) (hj.const_mul (coeff p)),integral_const_mul,
    integral_const_mul,he,hf] at hh
  linarith

end Wits.Gaussian.V11.Field

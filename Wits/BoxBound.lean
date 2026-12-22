/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxBlend

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 2200000
open Finset
set_option maxRecDepth 5000

theorem endpoint_bound {s : ℤ} {r : ℤ → ℤ} {a : ℤ} {t : Steps} (ho : ordered t)
    (he : costInt s r a t * 1000000 < 167754 * P * multiplier) :
    (∫ z, quad s r (pick a t z) z ∂noise) < (multiplier:ℝ)*0.167754 := by
  have hh : (costInt s r a t:ℝ)*1000000 < 167754*(P:ℝ)*(multiplier:ℝ) := by exact_mod_cast he
  apply lt_of_mul_lt_mul_left _ prec_real.le
  linarith only [source_est s r a t ho,hh]

theorem bound_pair {p : Parameters} (hk : p.k ≤ 0.2002)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) {d a : ℤ} {u t : Steps}
    (ho : ordered t) (hu : ordered u)
    (he : costInt 499800 (riskBill d u) a t * 1000000 < 167754 * P * multiplier)
    (hf : costInt 500200 (riskBill d u) a t * 1000000 < 167754 * P * multiplier) :
    p.cost (send p a t) (table d u) < 0.167754 := by
  let r := riskBill d u
  let f := fun (s : ℝ) (z : ℝ) => quad s r (pick a t z) z
  have h₁ : (∫ z, f 499800 z ∂noise) < (multiplier:ℝ)*0.167754 := by
    have h := endpoint_bound ho he
    push_cast at h
    exact h
  have h₂ : (∫ z, f 500200 z ∂noise) < (multiplier:ℝ)*0.167754 := by
    have h := endpoint_bound ho hf
    push_cast at h
    exact h
  have hi (s) : Integrable (f s) noise := quad_int s r a t ho
  obtain ⟨hj,hc⟩ := charge_formula p a t d u
  have h := integral_mono (hj.const_mul (multiplier:ℝ))
    (((hi 499800).const_mul (1-ratio p)).add ((hi 500200).const_mul (ratio p)))
    (fun z => blend hk hs hs' d u hu (pick a t z) z)
  simp only [Pi.add_apply] at h
  rw [integral_add ((hi 499800).const_mul _) ((hi 500200).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at h
  rw [hc]
  apply lt_of_mul_lt_mul_left _ multiplier_pos.le
  apply lt_of_le_of_lt h
  obtain ⟨h0,h1⟩ := ratio_ok hs hs'
  have hm := max_lt h₁ h₂
  apply lt_of_le_of_lt _ hm
  generalize (∫ z, f 499800 z ∂noise) = x
  generalize (∫ z, f 500200 z ∂noise) = y
  linarith only [mul_le_mul_of_nonneg_left (le_max_left x y) (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_left (le_max_right x y) h0]

end Wits.Gaussian.TableBound

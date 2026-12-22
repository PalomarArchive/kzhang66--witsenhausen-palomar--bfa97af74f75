/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14BranchProfile

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Spline Central
open Function
variable {p : Parameters} {a b l t v x y q ε c : ℝ} {S T P : ℝ → ℝ}
variable {n i j m : ℕ} {M : Mesh a b n} {H : Branch p a b}

open Fine
def fill (p : Parameters) (T : ℝ → ℝ) (a b q : ℝ) :=
  (q-active p T a b)/(b-a)

def positiveDensity (p : Parameters) (T : ℝ → ℝ) (a b q x : ℝ) :=
  (V13.Design.Mesh.weight p T x + fill p T a b q)/q

theorem filled_density (ht : T ∈ p.canonical) (hab : a < b) (hk : Icc a b ⊆ clear T)
    (hq : active p T a b < q) :
    ContinuousOn (positiveDensity p T a b q) (Icc a b) ∧
    (∀ x ∈ Icc a b, 0 < positiveDensity p T a b q x) ∧
    (∫ x in Icc a b, positiveDensity p T a b q x) = 1 := by
  have hq' := (active_nn ht a b).trans_lt hq
  have hp : 0 < fill p T a b q := div_pos (sub_pos.mpr hq) (sub_pos.mpr hab)
  have hc : ContinuousOn (V13.Design.Mesh.weight p T) (Icc a b) :=
    (intensity_cont p hk).rpow_const (fun _ _ => Or.inr (by norm_num))
  refine ⟨(hc.add continuousOn_const).div_const q,fun x hx =>
    div_pos (add_pos_of_nonneg_of_pos (weight_regular p (hk hx)).1 hp) hq',?_⟩
  unfold positiveDensity
  rw [integral_div,integral_add (finite_weight ht).1.integrableOn
    (show Integrable (fun _ => fill p T a b q) (volume.restrict (Icc a b)) from integrable_const _),setIntegral_const,Real.volume_real_Icc_of_le hab.le,
    smul_eq_mul,integral_Icc_eq_integral_Ioc,fill,
    mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
  change (active p T a b+(q-active p T a b))/q = 1
  rw [add_sub_cancel,div_self hq'.ne']

theorem fifth_density (hx : 0 ≤ x) (hy : 0 < y) (hq : 0 < q) :
    x^5 / ((x+y)/q)^4 ≤ x*q^4 := by
  have hz := pow_le_pow_left₀ hx (le_add_of_nonneg_right hy.le) 4
  rw [div_pow,div_div_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hx)
    (pow_nonneg hq.le 4)]

end Wits.Gaussian.V14

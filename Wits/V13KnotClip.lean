/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotSide

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Knots
open Central Refit Stage
variable {M r v m ρ : ℝ} {s : Set ℝ} {μ : Measure ℝ}

theorem hinge_weight (p : Parameters) (hs : MeasurableSet s) (hc : OrdConnected s) (hr : r ∈ s) :
    (∫ x in s, hinge r x ∂p.source) ≤ basic p*decay p r*((aux p).source.real s)^2/2 := by
  let ν := (aux p).source.restrict s
  let f := fun x => ν.real (near r x)
  have hh := near_int ν r
  have hk := density_set hs (show IntegrableOn f s (aux p).source from hh.1)
  have hf := density_set hs (hinge_int p r).integrableOn
  have hw := basic_pos p
  have hd := decay_pos p r
  have hu : (∫ x in s, dens p x * hinge r x) ≤
      ∫ x in s, (basic p*decay p r)*(dens (aux p) x * f x) := by
    apply setIntegral_mono_on hf.1 (hk.1.const_mul _) hs
    intro x hx
    have h1 := mul_le_mul_of_nonneg_left (strip_weight p hc hr hx)
      (mul_nonneg hw.le (dens_nn (aux p) x))
    rw [split_density]
    unfold f ν
    linarith only [h1]
  have he : ν.real univ = (aux p).source.real s := by simp [ν,Measure.real]
  rw [hf.2,integral_const_mul,hk.2] at hu
  refine hu.trans ?_
  have ht := mul_le_mul_of_nonneg_left hh.2 (mul_pos hw hd).le
  rw [he] at ht
  exact ht.trans_eq (by ring)

def price (p : Parameters) (s : Set ℝ) (m r : ℝ) :=
  (∫ x in s, max (x-r) 0 ∂p.source) - p.source.real s * max (m-r) 0
def mean (p : Parameters) (s : Set ℝ) (m : ℝ) :=
  (∫ x in s, x ∂p.source) = p.source.real s * m

theorem right_int (p : Parameters) (r : ℝ) : Integrable (fun x => max (x-r) 0) p.source := by
  apply ((id_int p).sub (integrable_const r)).norm.mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
  filter_upwards with x
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (le_max_right (x-r) (0:ℝ))]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem left_int (p : Parameters) (r : ℝ) : Integrable (fun x => max (r-x) 0) p.source := by
  have he : (fun x => max (r-x) 0) = fun x => max (x-r) 0 - (x-r) := by
    ext x
    rcases le_total x r with h|h
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)];ring
    rw [max_eq_right (by linarith),max_eq_left (by linarith)];ring
  rw [he]
  exact (right_int p r).sub ((id_int p).sub (integrable_const r))

theorem mean_sub (hm : mean p s m) (r : ℝ) :
    (∫ x in s, x-r ∂p.source) = p.source.real s * (m-r) := by
  rw [integral_sub (id_int p).integrableOn (integrable_const _),setIntegral_const,
    smul_eq_mul,show (∫ x in s, x ∂p.source) = _ from hm,mul_sub]

theorem flip_price (hm : mean p s m) (r : ℝ) :
    price p s m r = (∫ x in s, max (r-x) 0 ∂p.source) - p.source.real s * max (r-m) 0 := by
  have he (x : ℝ) : max (r-x) 0 = max (x-r) 0 - (x-r) := by
    rcases le_total x r with h|h
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)];ring
    rw [max_eq_right (by linarith),max_eq_left (by linarith)];ring
  simp_rw [he]
  rw [price,integral_sub (right_int p r).integrableOn (show IntegrableOn (fun x => x-r) s p.source from ((id_int p).sub (integrable_const r)).integrableOn),
    mean_sub hm]
  ring
end Knots

end Wits.Gaussian.V13

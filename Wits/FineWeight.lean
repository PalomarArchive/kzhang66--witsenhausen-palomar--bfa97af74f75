/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineQuadratic

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}

def clear (T : ℝ → ℝ) : Set ℝ := {x | AnalyticAt ℝ T x ∧ 0 < deriv T x}
def mass (p : Parameters) (T : ℝ → ℝ) (x : ℝ) :=
  (dens p x * deriv T x) ^ ((1:ℝ)/3)
def A (p : Parameters) (T : ℝ → ℝ) := p.k^2/12*(∫ x, mass p T x)^3

theorem clear_open (T : ℝ → ℝ) : IsOpen (clear T) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact hx.1.eventually_analyticAt.and (hx.1.deriv.continuousAt.eventually (lt_mem_nhds hx.2))
theorem clear_local (ht : T ∈ p.canonical) (a b : ℝ) : (Icc a b \ clear T).Finite := by
  obtain ⟨E,hE,he⟩ := (p.lemma_2_2 ht.1 ht.2.1 ht.2.2).2.2.2.2.2.2.1 a b
  exact hE.subset fun x h => by_contra fun hn => h.2 (he x h.1 hn)
theorem clear_ae (ht : T ∈ p.canonical) : ∀ᵐ x, x ∈ clear T := by
  have he : (clear T)ᶜ.Countable := by
    apply (Set.countable_iUnion (fun n : ℕ => (clear_local ht (-(n:ℝ)) n).countable)).mono
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n,abs_le.mp hn.le,hx⟩
  exact ae_iff.mpr (he.measure_zero volume)
theorem d_cont (p : Parameters) : Continuous (dens p) := by unfold dens gaussianPDFReal;fun_prop
theorem d_pos (p : Parameters) (x : ℝ) : 0 < dens p x := gaussianPDFReal_pos _ _ _ p.Vpos
theorem mass_cont (p : Parameters) (hx : x ∈ clear T) : ContinuousAt (mass p T) x :=
  (Real.continuousAt_rpow_const _ _ (.inr (by norm_num))).comp
    ((d_cont p).continuousAt.mul hx.1.deriv.continuousAt)
theorem mass_meas (p : Parameters) (T : ℝ → ℝ) : Measurable (mass p T) :=
  (Real.continuous_rpow_const (by norm_num : 0 ≤ (1:ℝ)/3)).measurable.comp
    ((d_cont p).measurable.mul (measurable_deriv T))
theorem mass_pos (p : Parameters) (hx : x ∈ clear T) : 0 < mass p T x :=
  Real.rpow_pos_of_pos (mul_pos (d_pos p x) hx.2) _
theorem mass_cube (p : Parameters) (hx : x ∈ clear T) :
    mass p T x ^3 = dens p x * deriv T x := by
  unfold mass
  rw [← Real.rpow_mul_natCast (mul_pos (d_pos p x) hx.2).le]
  norm_num
theorem mass_nn (ht : T ∈ p.canonical) (x : ℝ) : 0 ≤ mass p T x := by
  apply Real.rpow_nonneg
  apply mul_nonneg (d_pos ..).le
  by_cases hx : DifferentiableAt ℝ T x
  · have he := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (by simp)).mp
      hx.hasDerivAt.hasDerivWithinAt
    apply ge_of_tendsto he
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr ((Gain.target ht).inc.monotone (le_of_lt hy)))
      (sub_nonneg.mpr (le_of_lt hy))
  exact le_of_eq (deriv_zero_of_not_differentiableAt hx).symm

end Wits.Gaussian.Fine

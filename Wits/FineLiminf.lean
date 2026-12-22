/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineLower

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}

variable {L : ℕ → ℕ} {U D : ℕ → ℝ → ℝ} {q : ℕ → Bits}

theorem mass_positive (ht : T ∈ p.canonical) : 0 < (∫ x, mass p T x) := by
  apply (integral_pos_iff_support_of_nonneg (mass_nn ht) (mass_integrable ht)).mpr
  have h : Function.support (mass p T) =ᵐ[volume] (univ : Set ℝ) := by
    filter_upwards [clear_ae ht] with x hx
    exact ⟨fun _ => mem_univ x,fun _ => (mass_pos p hx).ne'⟩
  rw [measure_congr h]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

theorem sharp_lower (ht : p.T r ∈ p.canonical)
    (hl : Tendsto L atTop atTop) (hq : Tendsto q atTop (𝓝 r))
    (ha : ∀ n, Admissible p.source (U n) (D n))
    (hv : ∀ n, levels (L n) (U n))
    (he : ∀ n, p.d (q n) = p.fit (U n) ∨ p.d (q n) = D n)
    (hb : B < A p (p.T r)) :
    ∀ᶠ n in atTop, B < priced p L U D n := by
  have h0 := ((mass_exhaust ht (mass_integrable ht)).pow 3).const_mul (p.k^2/12)
  obtain ⟨j,hj⟩ := (h0.eventually (lt_mem_nhds hb)).exists
  let z := ∫ x in core (p.T r) j, mass p (p.T r) x
  have h1 : Continuous (fun y : ℝ => p.k^2/12*(y*z)^3) := by fun_prop
  have h2 : B < p.k^2/12*(1*z)^3 := by rw [one_mul];exact hj
  have hp : ∀ᶠ α in 𝓝[<] (1:ℝ), 0 < α :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  have hm : ∀ᶠ α in 𝓝[<] (1:ℝ), α < 1 := self_mem_nhdsWithin
  obtain ⟨α,hα,hα',hα''⟩ := (((h1.continuousWithinAt (s := Iio 1) (x := 1)).eventually
    (lt_mem_nhds h2)).and (hp.and hm)).exists
  exact (compact_lower ht hl hq ha hv he (core_compact _ j) (core_clear _ j)
    (α := α) ⟨hα'.le,hα''⟩).mono (fun _ h => lt_of_lt_of_le hα h)

end Wits.Gaussian.Fine

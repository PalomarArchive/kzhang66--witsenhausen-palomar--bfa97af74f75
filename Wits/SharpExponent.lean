/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpUpper

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}
open Central
variable {i : Bool} {c : jumps T} {C : Finset (jumps T)} {r e b : ℝ}

theorem dominates_power {α A : ℝ} (hα : 1/4 < α) (hb : 0 < b) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (A*e^α)^4 < b*e := by
  have h : 0 < α*(↑(4:ℕ):ℝ)-1 := by push_cast;linarith
  have hc : Tendsto (fun e : ℝ => A^4*e^(α*(↑(4:ℕ):ℝ)-1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow h.ne',mul_zero] using
      (((Real.continuous_rpow_const h.le).tendsto 0).mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_mul (A^4)
  filter_upwards [hc.eventually_lt_const hb,eventually_mem_nhdsWithin] with e he he'
  have hp : 0 < e := he'
  rw [Real.rpow_sub_one hp.ne',Real.rpow_mul_natCast hp.le,← mul_div_assoc,div_lt_iff₀ hp] at he
  rwa [mul_pow]

theorem exponent_optimal (ht : T ∈ p.canonical) (hj : (jumps T).Nonempty)
    (α A : ℝ) (hα : 1/4 < α) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ S, Admissible p.source S (p.fit T) ∧
      p.obs S = p.obs T ∧ p.cost S (p.fit T) ≤ p.optimum+e ∧
      A*e^α < p.act S (p.fit T) T (p.fit T) := by
  obtain ⟨x,hx⟩ := hj
  let c : jumps T := ⟨x,hx⟩
  have hp : 0 < priceQ p T false c := by
    have hd : 0 < dens p c.1 := gaussianPDFReal_pos _ _ _ p.Vpos
    have hw := width_pos c
    rw [priceQ,amp2,dist_first]
    exact div_pos (mul_pos hd (pow_pos (pow_pos hw 2) 2)) hw
  have hv : 0 < 2/p.k^2*subtotal p T false {c} := by
    rw [subtotal,Finset.sum_singleton]
    exact mul_pos (div_pos (by norm_num) p.Kpos) hp
  obtain ⟨b,hb,hb'⟩ := exists_between hv
  filter_upwards [match_budget ht hb.le hb',dominates_power (A := A) hα hb] with e he h'
  obtain ⟨S,ha,hs,hd,hh⟩ := he
  refine ⟨S,ha,hs,by unfold delta at hd;linarith,?_⟩
  have h1 := (h'.trans hh).trans_le (pow_le_pow_left₀ (part_min ..)
    (part_le p false S (p.fit T) T (p.fit T)) 2)
  rw [← pow_mul] at h1
  exact lt_of_not_ge fun hn => (not_le.mpr h1)
    (pow_le_pow_left₀ (le_max_of_le_left (Real.sqrt_nonneg _)) hn 4)

end Wits.Gaussian.Sharp

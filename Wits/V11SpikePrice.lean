/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11SpikeLimit
public import Wits.V11NoConstant

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace Spike
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S H G : ℝ → ℝ} {E : ℕ → Set ℝ} {s v w d L : ℝ}
def gap (f : ℝ → ℝ) (s d : ℝ) := f (s+d) + f (s-d) - 2 * f s

def profile (μ : Measure ℝ) (S : ℝ → ℝ) (I : Set ℝ) (v : ℝ) := error μ (put S I v)

theorem fixed_price (hx : Integrable (fun x => x^2) μ) (hs : Finite μ S)
    (hi : MeasurableSet I) (v s : ℝ) :
    let h := fitLaw μ (put S I v)
    μ.real I * (R h v - R h s) ≤ profile μ S I v - profile μ S I s := by
  let h := fitLaw μ (put S I v)
  have ht := put_finite hs hi v
  have hu := put_finite hs hi s
  have h1 := ht.posterior
  have h2 := error_le hx hu h1
  have he : (fun x => R h (put S I v x) - R h (put S I s x)) =
      I.indicator (fun _ => R h v - R h s) := by
    funext x
    by_cases hh : x ∈ I
    · rw [put_in hh,put_in hh,indicator_of_mem hh]
    rw [put_out hh,put_out hh,indicator_of_notMem hh,sub_self]
  change μ.real I * (R h v - R h s) ≤ error μ (put S I v) - error μ (put S I s)
  apply le_trans _ (sub_le_sub_left h2 _)
  rw [error_row hx ht,← integral_sub (h1.int ht) (h1.int hu)]
  change _ ≤ ∫ x, R h (put S I v x) - R h (put S I s x) ∂μ
  rw [he,integral_indicator_const _ hi,smul_eq_mul]

theorem Rare.spread (he : Rare μ S E L) (hx : Integrable (fun x => x^2) μ)
    (hs : Finite μ S) :
    ∃ s d a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a * μ.real (E n) ≤ gap (profile μ S (E n)) s d := by
  obtain ⟨s,d,h⟩ := positive_gap hx hs
  obtain ⟨a,ha,ha'⟩ := exists_between (sub_pos.mpr h)
  refine ⟨s,d,a,ha,?_⟩
  have ht := ((he.risk hs (s+d) (s+d)).sub (he.risk hs (s+d) s)).add
    ((he.risk hs (s-d) (s-d)).sub (he.risk hs (s-d) s))
  have h0 : a < R (fitLaw μ S) (s+d) - R (fitLaw μ S) s +
      (R (fitLaw μ S) (s-d) - R (fitLaw μ S) s) := by linarith
  filter_upwards [ht.eventually (lt_mem_nhds h0)] with n hn
  have hb := mul_le_mul_of_nonneg_left (le_of_lt hn) (he.pos n).le
  unfold gap
  linarith only [hb,fixed_price hx hs (he.meas n) (s+d) s,fixed_price hx hs (he.meas n) (s-d) s]

end Spike

end Wits.Gaussian.V11

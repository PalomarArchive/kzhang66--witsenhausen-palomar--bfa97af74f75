/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideExcess

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}

theorem near_move (ha : 0 < a) (he : 0 < ε) (hx : excess p T a x < ε) :
    |T (p.σ*x)-p.σ*x| ≤ (2+ε)*a := by
  have h := (excess_bounds p T a x).2.1.trans_lt hx
  have hh : |move p T a x| ≤ 2+ε := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith
  rw [move,abs_div,abs_of_pos ha,div_le_iff₀ ha] at hh
  exact hh

theorem near_risk (ha : 1 ≤ a) (hx : excess p T a x < 1) :
    R (p.fit T) (T (p.σ*x)) ≤ p.k^2*a^4 := by
  have hp := p.Kpos
  have h := (excess_bounds p T a x).2.2.trans_lt hx
  have hp' : 0 < a := by linarith
  have h' := (div_lt_iff₀ (by positivity : 0 < p.k^2*a^2)).mp h
  rw [one_mul] at h'
  exact h'.le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ha (by decide : 2 ≤ 4)) hp.le)

theorem near_segment (ht : T ∈ p.canonical) (ha : 10 ≤ a) (hk : K a = p.k^2)
    (hx : excess p T a x < 1) (hz : z ∈ Icc (p.σ*x) (p.σ*x+7*a)) :
    precise a (p.fit T) (T z) := by
  have hp : 0 < a := by linarith
  refine ⟨(finite ht.1).2 _,?_⟩
  have h := (Remote.canonical_policy ht).opt z (T (p.σ*x))
  unfold row at h
  have hm := near_move hp zero_lt_one hx
  have hh : |T (p.σ*x)-z| ≤ a^2 := abs_le.mpr (by
    constructor <;> nlinarith [(abs_le.mp hm).1,(abs_le.mp hm).2,hz.1,hz.2])
  have hq := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,← pow_mul,show (2*2:ℕ)=4 by decide] at hq
  rw [hk]
  linarith only [h,near_risk (by linarith : 1 ≤ a) hx,
    mul_le_mul_of_nonneg_left hq p.Kpos.le,
    mul_nonneg p.Kpos.le (sq_nonneg (T z-z))]

end Wits.Gaussian.Wide

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideDecode

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 3000000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}

def K (a : ℝ) := Real.exp (-(2*a^2))
def ceiling (a : ℝ) := 4/3+16*unitFactor/a+4/a^2
theorem scale (hk : 0 < k) (he : a^2 = Real.log (1/k)) : K a = k^2 := by
  rw [K,he,one_div,Real.log_inv,show -(2 * -Real.log k) = Real.log k + Real.log k by ring,
    Real.exp_add,Real.exp_log hk,sq]
theorem decay (ha : 0 < a) :
    decodeLoss (2*a) ≤ K a*(16*unitFactor*a + 4) := by
  have h := Resolution.tail_half (by positivity : 0 ≤ 2*a)
  rw [decodeLoss,bell_eq,Quad.shape,K,show (2*a)^2/2 = 2*a^2 by ring]
  rw [show (2*a)^2/2 = 2*a^2 by ring] at h
  linarith only [h]

theorem upper (μ : Measure ℝ) [IsProbabilityMeasure μ] (ha : 0 < a) :
    Jstar μ (K a) / (K a*a^2) ≤ ceiling a := by
  obtain ⟨t,_,hp,he,hr⟩ := lattice_strategy μ (by positivity : 0 < 4*a)
  rw [show (4*a)/2 = 2*a by ring] at hr
  have hk : 0 < K a := Real.exp_pos _
  apply (div_le_iff₀ (by positivity)).mpr
  apply (cost_lower hk hp).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left he hk.le) (hr.trans (decay ha))).trans_eq
  unfold ceiling
  field_simp
  ring

theorem ceiling_limit : Tendsto ceiling atTop (𝓝 (4/3)) := by
  have h1 := (tendsto_const_nhds (x := (4/3:ℝ)) (f := (atTop : Filter ℝ))).add
    (tendsto_id.const_div_atTop (16*unitFactor))
  have h := h1.add ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_div_atTop 4)
  rw [add_zero,add_zero] at h
  exact h

theorem upper_original (μ : Measure ℝ) [IsProbabilityMeasure μ] (hk : 0 < k) (hk' : k < 1) :
    Jstar μ (k^2)/(k^2*Real.log (1/k)) ≤ ceiling √(Real.log (1/k)) := by
  have hl := Real.log_pos ((one_lt_div hk).mpr hk')
  have h := upper μ (Real.sqrt_pos.mpr hl)
  rw [scale hk (Real.sq_sqrt hl.le),Real.sq_sqrt hl.le] at h
  exact h
end Wits.Gaussian.Wide

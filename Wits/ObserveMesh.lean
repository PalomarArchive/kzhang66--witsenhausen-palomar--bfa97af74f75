/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveSeries

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : ℝ}

def point (m N j : ℕ) : ℚ := -(m:ℚ)+2*m*j/N
def close (μ ν : Measure ℝ) (m N : ℕ) := ∀ j ≤ N,
  |density μ (point m N j)-density ν (point m N j)| ≤ (1/32:ℝ)^N
def amp (B : ℝ) := 1+4*scale (B/2)

theorem amp_pos (B : ℝ) : 0 < amp B := by unfold amp;linarith [scale_pos (B/2)]
variable {m N : ℕ} {y : ℝ}

theorem mesh_spec (hm : 0 < m) (hn : 0 < N) (hy : |y| ≤ m) :
    let v := fun j => (point m N j : ℝ)
    let h := 2*(m:ℝ)/N
    0 < h ∧ (∀ i j, v (i+j)-v i = (j:ℝ)*h) ∧
    ∀ j ≤ N, |y-v j| ≤ (N:ℝ)*h := by
  dsimp only [point]
  refine ⟨by positivity,?_,?_⟩
  · intro i j
    push_cast;ring
  intro j hj
  push_cast
  rw [mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
  have h1 : 2*(m:ℝ)*j/N ≤ 2*m := (div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left hj' (by positivity))
  have h2 : 0 ≤ 2*(m:ℝ)*j/N := by positivity
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hy).1,(abs_le.mp hy).2]

theorem mesh_estimate (h : prior μ B) (g : prior ν B) (hm : 0 < m)
    (hN : 4096*m^2 ≤ N) (hs : close μ ν m N) (hy : |y| ≤ m) :
    |density μ y - density ν y| ≤ amp B*(1/4:ℝ)^N := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨hh,hv,hx⟩ := mesh_spec hm hn hy
  have h0 := scale_pos (B/2)
  let ε := (1+2*scale (B/2))*(1/32:ℝ)^N
  have he : 0 ≤ ε := by unfold ε;positivity
  have hs' (j : ℕ) (hj : j ≤ N) :
      |approx μ N (point m N j)-approx ν N (point m N j)| ≤ ε := by
    have hj' : |(point m N j:ℝ)| ≤ m := by
      unfold point;push_cast
      have hu : (j:ℝ) ≤ N := by exact_mod_cast hj
      have hf : 2*(m:ℝ)*j/N ≤ 2*m := (div_le_iff₀ (by positivity)).mpr
        (mul_le_mul_of_nonneg_left hu (by positivity))
      rw [abs_le];constructor <;> linarith [show 0 ≤ 2*(m:ℝ)*j/N by positivity]
    have h1 := approx_err h hm hj' hN
    have h2 := approx_err g hm hj' hN
    unfold ε
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,
      (abs_le.mp h2).2,(abs_le.mp (hs j hj)).1,(abs_le.mp (hs j hj)).2]
  have hp := interpolate hh hv hx ((approx_poly μ N).sub (approx_poly ν N)) he hs'
  have h1 := approx_err h hm hy hN
  have h2 := approx_err g hm hy hN
  have hu : (6:ℝ)^N*ε ≤ (1+2*scale (B/2))*(1/4:ℝ)^N := by
    unfold ε
    rw [mul_left_comm,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
  have ht := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num : (1/32:ℝ) ≤ 1/4) N) h0.le
  unfold amp
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,
    (abs_le.mp h2).2,(abs_le.mp (hp.trans hu)).1,(abs_le.mp (hp.trans hu)).2,ht]

end Wits.Gaussian.Observe

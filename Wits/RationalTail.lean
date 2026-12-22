/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.TailConstant

@[expose] public section
/- Rational tail bounds with a single, common dyadic factor. -/
open MeasureTheory Set Filter Topology
namespace Wits.Gaussian.Quad
open Search Cutoff Parameters
set_option maxHeartbeats 1650000
def denomQ (σ : ℚ) := 256*(1+σ^2)
def exponentQ (σ : ℚ) (m : ℕ) := ⌊(m:ℚ)^2/denomQ σ⌋₊
def decayQ (σ : ℚ) (m : ℕ) := (1/2:ℚ)^(exponentQ σ m)
def srcQ (k σ : ℚ) := 2*(k^2*(4*σ^2)+(3+2*(σ+1))^2)
def noiseQ (σ : ℚ) := 2*(128*4+2*(2*(σ+1)+2)^2)

theorem decayQ_cast (σ : ℚ) (m : ℕ) :
    (decayQ σ m:ℝ) = (1/2:ℝ)^(exponentQ σ m) := by simp [decayQ]
theorem exp_le (σ : ℚ) (m : ℕ) :
    (exponentQ σ m:ℝ)*(256*(1+(σ:ℝ)^2)) ≤ (m:ℝ)^2 := by
  have h : 0 < denomQ σ := by unfold denomQ;positivity
  have he := (le_div_iff₀ h).mp (Nat.floor_le (by positivity : 0 ≤ (m:ℚ)^2/denomQ σ))
  unfold denomQ at he
  unfold exponentQ denomQ
  exact_mod_cast he

theorem exp_small (σ : ℚ) (m : ℕ) : exponentQ σ m ≤ m^2 := by
  have h : (exponentQ σ m:ℝ) ≤ (m:ℝ)^2 :=
    (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ 256*(1+(σ:ℝ)^2) by
      linarith [sq_nonneg (σ:ℝ)])).trans (exp_le σ m)
  exact_mod_cast h

theorem source_test (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k) (hs : (σ:ℝ) = p.σ) (m : ℕ) :
    (∫ x, p.srcTail m x ∂p.source) ≤ (srcQ k σ:ℝ)*decayQ σ m := by
  have hi : (exponentQ σ m:ℝ)*(256*p.σ^2) ≤ (m:ℝ)^2 := by
    rw [← hs];linarith [exp_le σ m,Nat.cast_nonneg (α := ℝ) (exponentQ σ m)]
  have hp := p.hs
  rw [decayQ_cast,srcQ]
  push_cast
  rw [hk,hs]
  apply effective_tail p.Vpos hi p.Kpos.le (by positivity : 0 < (3+2*(p.σ+1))^2)
    (p.srcTail m) (p.source_tail_nn _)
  · intro x hx
    exact indicator_of_notMem (show x ∉ {y : ℝ | (m:ℝ)/8 < |y|} from not_lt.mpr hx) _
  intro x
  by_cases h : (m:ℝ)/8 < |x|
  · rw [srcTail,indicator_of_mem (show x ∈ {y : ℝ | (m:ℝ)/8 < |y|} from h)]
  rw [srcTail,indicator_of_notMem (show x ∉ {y : ℝ | (m:ℝ)/8 < |y|} from h)]
  positivity

theorem noise_test {σ : ℚ} (hs : 0 < σ) (m : ℕ) :
    (∫ z, tail m ((σ:ℝ)+1) z ∂noise) ≤ (noiseQ σ:ℝ)*decayQ σ m := by
  have hi : (exponentQ σ m:ℝ)*(256*1) ≤ (m:ℝ)^2 := by
    linarith [exp_le σ m,show 0 ≤ (exponentQ σ m:ℝ)*(σ:ℝ)^2 by positivity]
  rw [decayQ_cast,noiseQ]
  push_cast
  have hh := effective_tail (v := 1) one_ne_zero (m := m) (i := exponentQ σ m)
    (by simpa using hi) (by norm_num : (0:ℝ) ≤ 128)
    (by positivity : 0 < 2*(2*((σ:ℝ)+1)+2)^2)
    (tail m ((σ:ℝ)+1)) (noise_tail_nn _ _)
  apply le_trans _ (le_of_eq (show 2*((128:ℝ)*(4*((1:NNReal):ℝ))+
      2*(2*((σ:ℝ)+1)+2)^2)*(1/2:ℝ)^(exponentQ σ m) = _ by simp))
  apply hh
  · intro z hz
    exact indicator_of_notMem (show z ∉ {y : ℝ | (m:ℝ)/2 < |y|} from
      not_lt.mpr (show |z| ≤ (m:ℝ)/2 by linarith [abs_nonneg z])) _
  intro z
  by_cases h : (m:ℝ)/2 < |z|
  · rw [tail,indicator_of_mem (show z ∈ {y : ℝ | (m:ℝ)/2 < |y|} from h)]
    apply (pow_le_pow_left₀ (by unfold Cutoff.W;positivity : 0 ≤ Cutoff.W m ((σ:ℝ)+1) z)
      (by unfold Cutoff.W;linarith : Cutoff.W m ((σ:ℝ)+1) z ≤ 8*|z|+(2*((σ:ℝ)+1)+2)) 2).trans
    linarith only [sq_nonneg (8*|z|-(2*((σ:ℝ)+1)+2)),sq_abs z]
  rw [tail,indicator_of_notMem (show z ∉ {y : ℝ | (m:ℝ)/2 < |y|} from h)]
  positivity
end Wits.Gaussian.Quad

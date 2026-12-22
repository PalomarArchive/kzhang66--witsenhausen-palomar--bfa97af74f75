/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OracleRaw

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Oracle
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

variable {p : Parameters} {a : Plant}

theorem hs (h : Matches a p) : p.σ ≤ (size a.s:ℝ) := (le_abs_self _).trans h.s.bound
theorem hk (h : Matches a p) : p.k ≤ (size a.k:ℝ) := (le_abs_self _).trans h.k.bound
theorem scale_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : scale x ≤ scale y := by
  unfold scale;gcongr

theorem floor_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (m : ℕ) : floorP y m ≤ floorP x m := by
  unfold floorP;gcongr

theorem cost_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (m : ℕ) : costTest x m ≤ costTest y m := by
  have hy := hx.trans_le h
  have hx' := scale_pos x
  have hy' := scale_pos y
  have hp := Cutoff.floor_pos y m
  have hp' := Cutoff.floor_pos x m
  unfold costTest radius E
  gcongr
  · exact scale_mono hx h
  exact floor_mono hx h m

theorem lip_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (m N : ℕ) : meshL x m N ≤ meshL y m N := by
  have hy := hx.trans_le h
  have hx' := scale_pos x
  have hy' := scale_pos y
  have hp := Cutoff.floor_pos y m
  have hp' := Cutoff.floor_pos x m
  have hb : B x m N ≤ B y m N := by unfold B;gcongr;exact scale_mono hx h
  have h1 : 0 ≤ B x m N := by unfold B;positivity
  have h2 := h1.trans hb
  unfold meshL
  gcongr
  exact floor_mono hx h m

theorem source_guard (h : Matches a p) (m : ℕ) :
    (∫ x, p.srcTail m x ∂p.source) ≤ (srcQ (size a.k) (size a.s):ℝ)*decayQ (size a.s) m := by
  have h1 := hs h
  have h2 := hk h
  have hp := p.hs
  have hp' := p.hk
  have hi : (exponentQ (size a.s) m:ℝ)*(256*p.σ^2) ≤ (m:ℝ)^2 := by
    apply le_trans _ (exp_le (size a.s) m)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [pow_le_pow_left₀ hp.le h1 2]
  rw [decayQ_cast,srcQ]
  push_cast
  refine le_trans (effective_tail p.Vpos hi p.Kpos.le
    (by positivity : 0 < (3+2*(p.σ+1))^2) (p.srcTail m) (p.source_tail_nn _) ?_ ?_) ?_
  · intro x hx
    exact indicator_of_notMem (show x ∉ {y : ℝ | (m:ℝ)/8 < |y|} from not_lt.mpr hx) _
  · intro x
    by_cases h : (m:ℝ)/8 < |x|
    · rw [srcTail,indicator_of_mem (show x ∈ {y : ℝ | (m:ℝ)/8 < |y|} from h)]
    rw [srcTail,indicator_of_notMem (show x ∉ {y : ℝ | (m:ℝ)/8 < |y|} from h)]
    positivity
  gcongr
  · exact mul_nonneg (by norm_num) (sq_nonneg p.σ)
  · exact pow_le_pow_left₀ hp.le h1 2

theorem noise_guard (h : Matches a p) (m : ℕ) :
    (∫ z, tail m (p.σ+1) z ∂noise) ≤ (noiseQ (size a.s):ℝ)*decayQ (size a.s) m := by
  have hp := p.hs
  have h1 := hs h
  have hu := hp.trans_le h1
  apply le_trans _ (noise_test (size_pos _) m)
  apply integral_mono (tail_integrable (by positivity) (by positivity))
    (tail_integrable (by positivity) (by positivity))
  intro z
  by_cases hz : (m:ℝ)/2 < |z|
  · simp only [tail,indicator_of_mem (show z ∈ {z : ℝ | (m:ℝ)/2 < |z|} from hz),Cutoff.W]
    gcongr
  simp only [tail,indicator_of_notMem (show z ∉ {z : ℝ | (m:ℝ)/2 < |z|} from hz)]
  exact le_rfl

end Wits.Gaussian.Oracle

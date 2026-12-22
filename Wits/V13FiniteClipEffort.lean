/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteClipRisk
public import Wits.V13FiniteExpTail

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

def past (b : ℝ) := {x : ℝ | b < |x|}.indicator (fun x => x^2)

theorem past_int (p : Parameters) (b : ℝ) : Integrable (past b) p.source :=
  p.source_moment.1.indicator (isOpen_lt continuous_const continuous_abs).measurableSet

theorem past_le (p : Parameters) (b : ℝ) (x : ℝ) : past b x ≤ removed p b x := by
  have hp := p.hs
  have hm : 0 ≤ outside (b/p.σ) (- (x/p.σ)) := indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hn : 0 ≤ outside (b/p.σ) (x/p.σ) := indicator_nonneg (fun _ _ => sq_nonneg _) _
  unfold past removed over
  by_cases ht : b < |x|
  · rw [indicator_of_mem (show x ∈ {x : ℝ | b < |x|} from ht)]
    have he : x^2 = p.σ^2/4*(4*(x/p.σ)^2) := by field_simp
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h] at ht
      apply le_add_of_le_of_nonneg _ hm
      exact (le_of_eq (indicator_of_mem (s := Ici (b/p.σ)) (f := fun t : ℝ => t^2)
        (show x/p.σ ∈ Ici (b/p.σ) from div_le_div_of_nonneg_right ht.le hp.le)).symm)
    rw [abs_of_nonpos h] at ht
    apply le_add_of_nonneg_of_le hn
    have ho : -(x/p.σ) ∈ Ici (b/p.σ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right ht.le hp.le
    unfold outside
    rw [indicator_of_mem ho,neg_sq]
  rw [indicator_of_notMem (show x ∉ {x : ℝ | b < |x|} from ht)]
  exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (add_nonneg hn hm))

theorem past_exp (p : Parameters) (hb : 0 ≤ b) :
    (∫ x, past b x ∂p.source) ≤ 2*p.σ^2*Real.exp (-(b^2/(4*p.σ^2))) :=
  (integral_mono (past_int _ _) (removed_int p hb).1 (past_le p b)).trans (removed_int p hb).2

theorem clip_move (hw : 0 < w) (n : ℕ) (x : ℝ) :
    (send w (n*w) x-x)^2 ≤ (lattice w (1/2) x-x)^2 + past (n*w) x := by
  unfold past
  by_cases hx : (n:ℝ)*w < |x|
  · rw [indicator_of_mem (show x ∈ {x : ℝ | (n:ℝ)*w < |x|} from hx)]
    obtain ⟨_,_,_,_,hv⟩ := finite_grid hw n x
    have ht := hv 0 (by simp) (by simp)
    simp only [Int.cast_zero,mul_zero,sub_zero] at ht
    have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs,sq_abs] at h
    exact h.trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [indicator_of_notMem (show x ∉ {x : ℝ | (n:ℝ)*w < |x|} from hx),add_zero]
  have ht := pow_le_pow_left₀ (abs_nonneg _) (nearer (le_of_not_gt hx) (lattice w (1/2) x)) 2
  rwa [sq_abs,sq_abs] at ht
end Wits.Gaussian.V13.Fin

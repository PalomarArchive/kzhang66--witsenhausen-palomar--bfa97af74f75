/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteClipEffort

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

def size (p : Parameters) (w t : ℝ) :=
  ⌈2*p.σ/w*Real.sqrt (Real.log (4*p.σ^2/t))⌉₊

theorem size_ge (p : Parameters) (hw : 0 < w) (t : ℝ) :
    Real.log (4*p.σ^2/t) ≤ ((size p w t:ℝ)*w)^2/(4*p.σ^2) := by
  have hp := p.hs
  let z := Real.log (4*p.σ^2/t)
  have hz : 2*p.σ*Real.sqrt z ≤ (size p w t:ℝ)*w := by
    apply (div_le_iff₀ hw).mp
    rw [mul_div_right_comm]
    exact Nat.le_ceil _
  have hn : z ≤ (Real.sqrt z)^2 := (Real.sqrt_le_iff.mp le_rfl).2
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (Real.sqrt z)^2*(4*p.σ^2) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (2*p.σ*Real.sqrt z)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hz _

theorem size_cost (p : Parameters) (hw : 0 < w) (ht : 0 < t) :
    (∫ x, past (size p w t*w) x ∂p.source) ≤ t/2 := by
  have hp := p.hs
  apply (past_exp p (by positivity : 0 ≤ (size p w t:ℝ)*w)).trans
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (size_ge p hw t)))
    (by positivity : 0 ≤ 2*p.σ^2)).trans_eq
  rw [Real.exp_neg,Real.exp_log (by positivity)]
  field_simp
  ring

theorem clipped_total (p : Parameters) (n : ℕ) (hw : 0 < w) :
    let S := send w (n*w)
    Admissible p.source S S ∧
      (∫ x, (S x-x)^2 ∂p.source) ≤ M p w + (∫ x, past (n*w) x ∂p.source) ∧
      (∫ q, squareErr S S q ∂p.source.prod noise) ≤ 8*((w/2)*bell (w/2)+TableBound.Q (w/2)) := by
  intro S
  have hm : Measurable S := can_send _ _
  obtain ⟨hr,hh⟩ := clipped_risk p.source hw (by positivity : 0 ≤ (n:ℝ)*w)
    (show (n:ℝ)*w ∈ grid w from ⟨n,by push_cast;ring⟩)
  have hi : Integrable (fun x => (lattice w (1/2) x-x)^2) p.source := effort_int hw _
  have hj := past_int p (n*w)
  have he : Integrable (fun x => (S x-x)^2) p.source := by
    apply (hi.add hj).mono' ((hm.sub measurable_id).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact clip_move hw n x
  refine ⟨⟨hm,hm,he,hr⟩,?_,hh⟩
  unfold M
  simp_rw [nearest hw,sq_abs]
  rw [← integral_add hi hj]
  exact integral_mono he (hi.add hj) (clip_move hw n)

theorem finite_price (p : Parameters) (hw : 0 < w) (ht : 0 < t) :
    let S := send w (size p w t*w)
    Admissible p.source S S ∧
      p.cost S S/p.k^2 ≤ M p w + t/2 + 8*((w/2)*bell (w/2)+TableBound.Q (w/2))/p.k^2 := by
  intro S
  obtain ⟨ha,hb,hc⟩ := clipped_total p (size p w t) hw
  refine ⟨ha,?_⟩
  rw [cost,J,add_div,mul_div_cancel_left₀ _ p.Kpos.ne']
  exact add_le_add (hb.trans (add_le_add le_rfl (size_cost p hw ht)))
    (div_le_div_of_nonneg_right hc p.Kpos.le)
end Wits.Gaussian.V13.Fin

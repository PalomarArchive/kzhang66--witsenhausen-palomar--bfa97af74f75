/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveTheorem
public import Wits.OracleCover

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000
variable {p : Parameters} {S T h d : ℝ → ℝ}

theorem phi_diff (x y u : ℝ) : |gaussianPDFReal x 1 u-gaussianPDFReal y 1 u| ≤ |x-y| := by
  have hb (t : ℝ) (_ : |t| ≤ max |x| |y|) : |(u-t)*W t u| ≤ 1 := by
    rw [abs_mul,abs_of_pos (Wpos t u)];exact weighted_abs t u
  have he := Cutoff.mv (fun t => WD t u) hb (le_max_left _ _) (le_max_right _ _)
  have eq (v : ℝ) : W u v = W v u := by unfold W;rw [show (v-u)^2=(u-v)^2 by ring]
  rw [normalize,normalize,eq x,eq y,← mul_sub,abs_mul,abs_of_pos norm_pos]
  exact (mul_le_of_le_one_left (abs_nonneg _) Quad.norm_one).trans (by simpa using he)

theorem obs_read (ha : Admissible p.source S d) (y : ℝ) :
    Integrable (fun x => gaussianPDFReal (S x) 1 y) p.source ∧
    p.obs S y = ∫ x, gaussianPDFReal (S x) 1 y ∂p.source := by
  refine ⟨ki p.source ha.sig y,?_⟩
  unfold Parameters.obs density
  rw [integral_map ha.sig.aemeasurable (by apply Continuous.aestronglyMeasurable;unfold gaussianPDFReal;fun_prop)]

theorem obs_dist (ha : Admissible p.source S d) (ht : Admissible p.source T h)
    (y : ℝ) : |p.obs S y-p.obs T y| ≤ Real.sqrt (∫ x, (S x-T x)^2 ∂p.source) := by
  obtain ⟨hi,he⟩ := obs_read ha y
  obtain ⟨hj,hf⟩ := obs_read ht y
  have hu := (signal_moment p.source_moment.1 ha).1
  have hv := (signal_moment p.source_moment.1 ht).1
  have hd : Integrable (fun x => (S x-T x)^2) p.source := by
    have h1 := ha.sig
    have h2 := ht.sig
    apply ((hu.add hv).const_mul 2).mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    linarith [sq_nonneg (S x+T x)]
  let a := p.obs S y-p.obs T y
  have he' := integral_mono ((hi.sub hj).const_mul (2*a)) (hd.add (integrable_const (a^2)))
  have hh (x : ℝ) : 2*a*(gaussianPDFReal (S x) 1 y-gaussianPDFReal (T x) 1 y) ≤
      (S x-T x)^2 + a^2 := by
    linarith only [sq_le_sq.mpr (phi_diff (S x) (T x) y),
      sq_nonneg (a-(gaussianPDFReal (S x) 1 y-gaussianPDFReal (T x) 1 y))]
  specialize he' hh
  simp only [Pi.sub_apply,Pi.add_apply,integral_const_mul,integral_sub hi hj,
    integral_add hd (integrable_const (a^2)),integral_const,probReal_univ,one_smul,
    ← he,← hf] at he'
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  unfold a at he'
  linarith

end Wits.Gaussian.Observe

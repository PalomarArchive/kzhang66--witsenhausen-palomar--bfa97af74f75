/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObservePenalty

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {p : Parameters} {S T h d : ℝ → ℝ}

theorem signal_away (ha : Admissible p.source S d) (he : delta p S d ≤ 1)
    {r a : ℝ} (hr : reach p*(1+a) ≤ r) :
    (∫ u, away r u ∂p.source.map S) ≤
      fine p * delta p S d + wt p * (∫ x, away a x ∂p.source) := by
  letI : IsProbabilityMeasure (p.source.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  obtain ⟨U,hu,had,hl⟩ := excess_formula p.Kpos p.source_moment.1 ha
  have h1 := row_int (fitted_admissible p.source_moment.1 ha) (p.k^2)
  have h2 := row_int had (p.k^2)
  have hf := prior_budget ha he
  have hg (y : ℝ) : |p.fit S y| ≤ 2*|y|+budget p :=
    (post_growth hf.1 y).trans (add_le_add le_rfl hf.2)
  have hx := away_int p.source_moment.1 a
  have h0 := R_zero (budget_pos p).le hg
  have hv := away_int hf.1 r
  have hm := (away_meas r).aestronglyMeasurable (μ := p.source.map S)
  rw [integral_map ha.sig.aemeasurable hm]
  apply le_trans (integral_mono ((integrable_map_measure hm ha.sig.aemeasurable).mp hv)
    (((h1.sub h2).const_mul (fine p)).add (hx.const_mul (wt p)))
    (fun x => away_row (u := S x) h0 (hu x).1 hr))
  simp only [Pi.add_apply,integral_add ((h1.sub h2).const_mul (fine p)) (hx.const_mul (wt p)),
    integral_const_mul]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (fine_pos p).le
  exact hl.trans (sub_le_sub_right (refit p.source_moment.1 ha (p.k^2)) _)

def residual (p : Parameters) := 4*(wt p*(2*(4*p.σ^2+1))+10)
theorem residual_pos (p : Parameters) : 0 < residual p := by
  have := wt_pos p;unfold residual;positivity

structure Wide (p : Parameters) (m r i : ℕ) : Prop where
  src : (i:ℝ)*(256*p.σ^2) ≤ (r:ℝ)^2
  noise : (i:ℝ)*256 ≤ (r:ℝ)^2
  width : 2*reach p*(1+(r:ℝ)/8) ≤ m
  depth : i ≤ m^2

theorem obs_away (ha : Admissible p.source S d) (he : delta p S d ≤ 1)
    {m r i : ℕ} (hw : Wide p m r i) :
    (∫ y, away m y*p.obs S y) ≤
      4*fine p*delta p S d + residual p*(1/2:ℝ)^i := by
  letI : IsProbabilityMeasure (p.source.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  have hr : reach p*(1+(r:ℝ)/8) ≤ (m:ℝ)/2 := by linarith [hw.width]
  have h2 : (r:ℝ)/8 ≤ (m:ℝ)/2 := by
    apply le_trans _ hr
    have hp := reach_min p
    linarith [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 1+(r:ℝ)/8),
      Nat.cast_nonneg (α := ℝ) r]
  have hn : (∫ z, away ((m:ℝ)/2) z ∂noise) ≤ 10*(1/2:ℝ)^i := by
    have hi : (i:ℝ) * (256*((1:ℝ≥0):ℝ)) ≤ (r:ℝ)^2 := by simpa using hw.noise
    have hh := away_gauss one_ne_zero hi h2
    rw [NNReal.coe_one] at hh
    change (∫ z, away ((m:ℝ)/2) z ∂gaussianReal 0 1) ≤ _
    linarith only [hh]
  have hx : (∫ x, away ((r:ℝ)/8) x ∂p.source) ≤ 2*(4*p.σ^2+1)*(1/2:ℝ)^i :=
    away_gauss p.Vpos hw.src le_rfl
  apply le_trans (away_obs (prior_budget ha he) (by linarith : 2*((m:ℝ)/2) ≤ m)).2
  unfold residual
  linarith only [hn,signal_away ha he hr,mul_le_mul_of_nonneg_left hx (wt_pos p).le]

end Wits.Gaussian.Observe

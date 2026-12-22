/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StateTable
public import Wits.GridPolicy

@[expose] public section
/- L1077–1081. Integrate the state-cell estimates using the source tail
   from (C.1). The cost uses the implemented rational receiver. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Grid Cutoff
set_option maxHeartbeats 1000000
variable (p : Parameters)

def srcTail (m : ℕ) := {x : ℝ | (m:ℝ)/8 < |x|}.indicator
  (fun x => p.k^2*x^2+(3+2*(p.σ+1))^2)

theorem srcTail_int (m : ℕ) : Integrable (p.srcTail m) p.source :=
  ((p.source_moment.1.const_mul _).add (integrable_const _)).indicator
    (measurableSet_lt measurable_const (continuous_id.abs.measurable))

theorem step_int {A : ℝ → ℝ} (ha : RationalStep A) : Integrable A p.source := by
  obtain ⟨M,hM⟩ := (ha.finite.image (fun x : ℝ => |x|)).bddAbove
  apply (integrable_const M).mono' ha.meas.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact hM (mem_image_of_mem _ (mem_range_self x))

theorem zero_estimate {d : ℝ → ℝ} (hd : ∀ y, |d y| ≤ 2*|y|+2*(p.σ+1)+1) (x : ℝ) :
    row (p.k^2) (R d) x 0 ≤ p.k^2*x^2+(3+2*(p.σ+1))^2 := by
  have hs := p.hs
  have hh := R_zero (by positivity : 0 ≤ 2*(p.σ+1)+1)
    (fun y => by rw [← add_assoc]; exact hd y)
  rw [row,zero_sub,neg_sq]
  linarith

theorem cost_from_cells {m : ℕ} {τ a : ℝ} (ha : 0 ≤ a)
    {A C : ℝ → ℝ} (hA : RationalStep A) (hC : Integrable C p.source)
    (ht : (∫ x, p.srcTail m x ∂p.source) ≤ τ)
    (hin : ∀ x : ℝ, |x| ≤ (m:ℝ)/8 → |A x-C x| ≤ a)
    (hout : ∀ x : ℝ, (m:ℝ)/8 < |x| → A x = 0 ∧ 0 ≤ C x ∧
      C x ≤ p.k^2*x^2+(3+2*(p.σ+1))^2) :
    |(∫ x, A x ∂p.source) - ∫ x, C x ∂p.source| ≤ a+τ := by
  have h1 := p.step_int hA
  have h2 := p.srcTail_int m
  have h (x) : |A x-C x| ≤ a + p.srcTail m x := by
    by_cases hx : (m:ℝ)/8 < |x|
    · obtain ⟨he,hn,hu⟩ := hout x hx
      rw [srcTail,indicator_of_mem (show x ∈ {y : ℝ | (m:ℝ)/8 < |y|} from hx),
        he,zero_sub,abs_neg,abs_of_nonneg hn]
      exact hu.trans (le_add_of_nonneg_left ha)
    rw [srcTail,indicator_of_notMem (show x ∉ {y : ℝ | (m:ℝ)/8 < |y|} from hx),add_zero]
    exact hin x (not_lt.mp hx)
  rw [← integral_sub h1 hC]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono ((h1.sub hC).abs) ((integrable_const a).add h2) h).trans
  change (∫ x, a + p.srcTail m x ∂p.source) ≤ a+τ
  rw [integral_add (integrable_const _) h2,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  exact add_le_add le_rfl ht

theorem stage_admissible {S d : ℝ → ℝ} (hm : RationalStep S) (hd : RationalStep d)
    (hs : ∀ x, |S x| ≤ 2*|x|+p.D+1/p.k) (hg : ∀ y, |d y| ≤ 2*|y|+2*(p.σ+1)+1) :
    Admissible p.source S d := by
  have h1 := p.hs
  have h2 := p.hk
  have h3 : 0 < p.D := p.family.hd
  apply p.growth_admissible hm.meas hd.meas (by positivity : 0 ≤ p.D+1/p.k+2*(p.σ+1)+1)
  · intro x
    linarith [hs x]
  intro y
  linarith [hg y,show 0 < 1/p.k by positivity]

theorem state_average {m N : ℕ} {τ : ℝ} (ht : 0 < τ)
    {r : Bits} {A S d : ℝ → ℝ} (ho : Observation p.σ m N τ r d)
    (hc : p.StateData m τ r d A S) (he : (∫ x, p.srcTail m x ∂p.source) ≤ τ) :
    |(∫ x, A x ∂p.source)-p.family.tests.base (profile r)| ≤ 6*τ ∧
    p.cost S d ≤ (∫ x, A x ∂p.source)+3*τ := by
  have ha := p.stage_admissible hc.finite.1 ho.rational hc.growth ho.growth
  have h0 (g : ℝ → ℝ) (x v) : 0 ≤ row (p.k^2) (R g) x v :=
    add_nonneg (mul_nonneg p.Kpos.le (sq_nonneg _)) (R_nn _ _)
  constructor
  · have hi : Integrable (p.family.leastRow (profile r)) p.source :=
      (p.family.signal_feasible _).2
    have hb := p.cost_from_cells (by positivity : 0 ≤ 5*τ) hc.finite.2 hi he
      (fun x hx => (hc.small x hx).2.1) (by
        intro x hx
        refine ⟨(hc.outside x hx).2,h0 (p.d r) x (p.T r x),?_⟩
        exact ((p.signal_last r x).1 0).trans (p.zero_estimate
          (fun y => (trial_bound p.hs (profile r) y).trans (le_add_of_nonneg_right zero_le_one)) x))
    exact hb.trans (by linarith)
  have hb := p.cost_from_cells (by positivity : 0 ≤ 2*τ) hc.finite.2 (row_int ha (p.k^2)) he
    (fun x hx => (hc.small x hx).1) (by
      intro x hx
      refine ⟨(hc.outside x hx).2,h0 _ _ _,?_⟩
      rw [(hc.outside x hx).1]
      exact p.zero_estimate ho.growth x)
  rw [cost,J_row ha]
  linarith only [(abs_le.mp hb).1]
end Wits.Gaussian.Parameters

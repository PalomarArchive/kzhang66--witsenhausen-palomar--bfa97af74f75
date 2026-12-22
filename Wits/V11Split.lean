/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GridConstruction
public import Wits.SearchStages
public import Wits.CanonicalPoints

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

def Encodes (p : Parameters) (A : ℝ → ℝ) (r : Bits) : Prop :=
  p.d r = p.fit A ∧ p.F r = p.cost (p.T r) (p.d r) ∧
    ∀ j, p.family.tests.V r j = p.T r (p.x j)

def fittedCost (p : Parameters) (A : ℝ → ℝ) := p.cost A (p.fit A)
def regret (p : Parameters) (A : ℝ → ℝ) :=
  ∫ x, p.excess (p.fit A) x (A x) ∂p.source

theorem encode_signal (ha : Admissible p.source A (p.fit A))
    (hc : fittedCost p A ≤ p.k^2*p.σ^2) : ∃ r, Encodes p A r := by
  letI : IsProbabilityMeasure (p.source.map A) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  obtain ⟨a,he⟩ := represent_receiver (signal_moment p.source_moment.1 ha).2.1 (p.signal_norm ha hc)
  obtain ⟨r,hr,hv,hf⟩ := p.family.tests.joint_representation a
  refine ⟨r,?_,?_,?_⟩
  · rw [d,hr,he];rfl
  · unfold Parameters.T d
    rw [hr,p.cost_profile]
    exact hf
  · unfold Parameters.T
    rw [hr]
    exact hv

theorem eq_S20_1 {r : Bits} (ha : Admissible p.source A (p.fit A)) (he : Encodes p A r) :
    fittedCost p A-p.optimum = regret p A+(p.F r-p.optimum) ∧
      0 ≤ regret p A ∧ 0 ≤ p.F r-p.optimum := by
  obtain ⟨h,_,ho⟩ := p.decoded r
  have hj : regret p A = fittedCost p A-p.F r := by
    unfold regret excess fittedCost
    rw [← he.1,he.2.1]
    rw [← he.1] at ha
    simp_rw [p.minimum_eq]
    rw [integral_sub (row_int ha _) (row_int h _),cost,J_row ha,J_row h]
  refine ⟨by linarith,?_,by linarith [he.2.1]⟩
  apply integral_nonneg
  intro x
  change 0 ≤ p.excess (p.fit A) x (A x)
  unfold excess
  rw [← he.1,p.minimum_eq]
  exact sub_nonneg.mpr ((p.signal_last r x).1 _)

open Search.Machine
theorem prefix_test {plan : p.Plan} (w : plan.Output) (q : ℕ) (r : Bits) :
    take (w.e.width q) r ∈ survivors q (w.scores q) ↔ w.e.pass q r := by
  rw [survives_iff (w.rational_input q),bits_take]
  unfold Data.pass Data.scoreAt
  rw [trunc_twice _ le_rfl]

theorem calibrated_score {plan : p.Plan} (w : plan.Output) (q : ℕ) (r : Bits) :
    |w.e.scoreAt q r - w.e.z q - (p.F r - p.optimum)| ≤ η q := by
  have h := abs_le.mp (w.e.err q r)
  rw [w.obj] at h
  have h' := p.score_bounds w.e w.obj q
  unfold Data.scoreAt
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem prefix_if_close {plan : p.Plan} (w : plan.Output) (q : ℕ) {r : Bits}
    (ha : Admissible p.source A (p.fit A)) (he : Encodes p A r)
    (hc : fittedCost p A-p.optimum ≤ 2*η q) :
    take (w.e.width q) r ∈ survivors q (w.scores q) := by
  obtain ⟨hs,hn,_⟩ := eq_S20_1 ha he
  apply (prefix_test w q r).mpr
  unfold Data.pass
  linarith [(abs_le.mp (calibrated_score w q r)).2]

end Wits.Gaussian.V11

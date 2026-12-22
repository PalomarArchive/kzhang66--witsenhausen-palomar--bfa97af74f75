/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Trial

@[expose] public section
/- Lemma 4.2, starting from arbitrary Borel signals and receivers in
   the Gaussian product channel. The sequence of test points can be any
   sequence, in particular the rational enumeration in Section 4. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace Wits.Gaussian
open Search
set_option maxHeartbeats 900000

structure Parameters where
  k : ℝ
  σ : ℝ
  hk : 0 < k
  hs : 0 < σ
  x : ℕ → ℝ

namespace Parameters
variable (p : Parameters)
def source := gaussianReal 0 (⟨p.σ^2,sq_nonneg _⟩ : ℝ≥0)
instance : IsProbabilityMeasure p.source := by unfold source; exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
theorem Kpos : 0 < p.k^2 := sq_pos_of_pos p.hk
theorem Vpos : (⟨p.σ^2,sq_nonneg _⟩ : ℝ≥0) ≠ 0 :=
  fun h => (sq_pos_of_pos p.hs).ne' (congrArg (fun v : ℝ≥0 => (v:ℝ)) h)
theorem source_moment : Integrable (fun x : ℝ => x^2) p.source ∧ (∫ x, x^2 ∂p.source) = p.σ^2 :=
  variance p.Vpos

def D := (2+2*(p.σ+1))/p.k
def family : Family where
  μ := p.source
  prob := inferInstance
  moment := p.source_moment.1
  K := p.k^2
  hk := p.Kpos
  D := p.D
  hd := by have := p.hk; have := p.hs; unfold D; positivity
  R := fun a => R (trial p.σ a)
  cont := fun a => R_cont (trial_cont _ _) (by have := p.hs; positivity) (trial_bound p.hs a)
  nn := fun _ => R_nn _
  at_zero := by
    intro a
    apply (R_zero (by have := p.hs; positivity) (trial_bound p.hs a)).trans
    unfold D
    have := p.hk
    field_simp <;> exact le_rfl
  points := p.x

def F := p.family.tests.total
def d (r : Bits) := trial p.σ (profile r)
def T (r : Bits) := p.family.signal (profile r)
def cost := J p.source (p.k^2)
def optimum := Jstar p.source (p.k^2)

theorem admissible_profile (a : Profile) :
    Admissible p.source (p.family.signal a) (trial p.σ a) := by
  apply admissible_of_row p.Kpos (p.family.signal_meas a) (trial_cont _ _)
    (by have := p.hs; positivity) (trial_bound p.hs a)
  exact (p.family.signal_feasible a).2

theorem cost_profile (a : Profile) :
    p.cost (p.family.signal a) (trial p.σ a) = p.family.cost a (p.family.signal a) :=
  J_row (p.admissible_profile a) _

theorem signal_last (r : Bits) (x : ℝ) : Last (p.k^2) (R (p.d r)) x (p.T r x) :=
  p.family.signal_last (profile r) x

theorem decoded (r : Bits) : Admissible p.source (p.T r) (p.d r) ∧
    p.F r ≥ p.cost (p.T r) (p.d r) ∧ p.cost (p.T r) (p.d r) ≥ p.optimum := by
  have ha := p.admissible_profile (profile r)
  exact ⟨ha,(p.cost_profile _).le.trans (p.family.within_family.1 r),cost_lower p.Kpos ha⟩

theorem zero_policy : Admissible p.source (fun _ => 0) (fun _ => 0) ∧
    p.cost (fun _ => 0) (fun _ => 0) = p.k^2*p.σ^2 := by
  have hz : squareErr (fun _ => 0) (fun _ => 0) = fun _ => 0 := by funext t; simp [squareErr]
  refine ⟨⟨measurable_const,measurable_const,?_,?_⟩,?_⟩
  · simpa using p.source_moment.1
  · rw [hz]; exact integrable_zero _ _ _
  · simp [cost,J,hz,p.source_moment.2]

theorem signal_norm {S h : ℝ → ℝ} (ha : Admissible p.source S h)
    (hc : p.cost S h ≤ p.k^2*p.σ^2) : Real.sqrt (∫ u, u^2 ∂p.source.map S) ≤ 2*p.σ := by
  have hb : (∫ x, (S x-x)^2 ∂p.source) ≤ p.σ^2 := by
    apply le_of_mul_le_mul_left _ p.Kpos
    exact (le_add_of_nonneg_right (integral_nonneg (μ := p.source.prod noise)
      (f := squareErr S h) fun _ => sq_nonneg _)).trans hc
  have hs := (signal_moment p.source_moment.1 ha).2.2
  rw [p.source_moment.2] at hs
  exact (Real.sqrt_le_iff).mpr ⟨by linarith [p.hs], by linarith⟩

theorem represented {S h : ℝ → ℝ} (ha : Admissible p.source S h)
    (hc : p.cost S h ≤ p.k^2*p.σ^2) :
    ∃ r, p.d r = post (p.source.map S) ∧ p.F r = p.cost (p.T r) (p.d r) ∧
      p.F r ≤ p.cost S (post (p.source.map S)) ∧ p.cost S (post (p.source.map S)) ≤ p.cost S h := by
  letI : IsProbabilityMeasure (p.source.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  obtain ⟨a,he⟩ := represent_receiver (signal_moment p.source_moment.1 ha).2.1 (p.signal_norm ha hc)
  obtain ⟨r,hr,_,hf⟩ := p.family.tests.joint_representation a
  have hd : p.d r = post (p.source.map S) := by rw [d,hr,he]
  have ha' := fitted_admissible p.source_moment.1 ha
  have ht : p.family.feasible a S := by
    refine ⟨ha.sig,?_⟩
    change Integrable (fun x => row (p.k^2) (R (trial p.σ a)) x (S x)) p.source
    rw [he]
    exact (ha.effort.const_mul _).add ha'.est.integral_prod_left
  refine ⟨r,hd,?_,?_,refit p.source_moment.1 ha _⟩
  · unfold T d
    rw [hr,p.cost_profile]
    exact hf
  · have h1 : p.cost S (post (p.source.map S)) = p.family.cost a S := by
      apply (J_row ha' _).trans
      change _ = ∫ x, row (p.k^2) (R (trial p.σ a)) x (S x) ∂p.source
      rw [he]
    rw [h1]
    exact hf.le.trans (p.family.cheaper a ht)

theorem every_competitor {S h : ℝ → ℝ} (ha : Admissible p.source S h) :
    ∃ r, p.F r ≤ p.cost S h := by
  rcases le_total (p.cost S h) (p.k^2*p.σ^2) with hc|hc
  · obtain ⟨r,_,_,h1,h2⟩ := p.represented ha hc
    exact ⟨r,h1.trans h2⟩
  · obtain ⟨r,_,_,h1,h2⟩ := p.represented p.zero_policy.1 p.zero_policy.2.le
    exact ⟨r,h1.trans (h2.trans (p.zero_policy.2.le.trans hc))⟩

theorem below_optimum {c : ℝ} (hc : ∀ S h, Admissible p.source S h → c ≤ p.cost S h) :
    c ≤ p.optimum := by
  unfold optimum Jstar
  refine le_csInf ⟨_,_,_,p.zero_policy.1,rfl⟩ ?_
  rintro _ ⟨S,h,ha,rfl⟩
  exact hc S h ha

/-- All assertions of Lemma 4.2. No assumption about finite evaluation,
    optimal-policy existence or stream domination is used. -/
theorem lemma_4_2 :
    (∀ r, p.F r ≥ p.cost (p.T r) (p.d r) ∧ p.cost (p.T r) (p.d r) ≥ p.optimum) ∧
    (∀ S h, Admissible p.source S h → ∃ r, p.F r ≤ p.cost S h) ∧
    sInf (range p.F) = p.optimum := by
  have hl (r) : p.optimum ≤ p.F r := (p.decoded r).2.2.trans (p.decoded r).2.1
  refine ⟨fun r => (p.decoded r).2,fun _ _ => p.every_competitor,le_antisymm ?_ ?_⟩
  · apply p.below_optimum
    intro S h ha
    obtain ⟨r,hr⟩ := p.every_competitor ha
    have hb : BddBelow (range p.F) := ⟨p.optimum,by rintro _ ⟨t,rfl⟩; exact hl t⟩
    exact (csInf_le hb (mem_range_self r)).trans hr
  · exact le_csInf (range_nonempty p.F) (by rintro _ ⟨r,rfl⟩; exact hl r)
end Parameters
end Wits.Gaussian

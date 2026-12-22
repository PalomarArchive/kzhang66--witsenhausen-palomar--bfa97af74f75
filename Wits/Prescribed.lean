/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StateExpected

@[expose] public section
/- L1073. Quantize the prescribed values of the truncated stream.
   On states outside the cutoff the unmodified table is zero. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Grid Cutoff
set_option maxHeartbeats 950000
variable (p : Parameters)
def includedAt (m N j : ℕ) := j < N ∧ |p.x j| ≤ (m:ℝ)/8
instance (m N j : ℕ) : Decidable (p.includedAt m N j) := by unfold includedAt;infer_instance
def labelValue (m N n : ℕ) (s : Bits) (j : ℕ) : ℚ :=
  if p.includedAt m N j then down n (p.family.tests.V (trunc (2*N^2) s) j) else 0
def edited (m N n : ℕ) (s : Bits) (S : ℝ → ℝ) := write p.x (p.labelValue m N n s) S N

theorem prescribed_bound (s : Bits) (j : ℕ) :
    |p.family.tests.V s j| ≤ 2*|p.x j|+p.D := by
  rw [Tests.V,abs_mul,abs_of_pos (p.family.tests.pos j)]
  exact mul_le_of_le_one_right (p.family.tests.pos j).le (value_unit _)

theorem labels_bound (m N n : ℕ) (s : Bits) (j : ℕ) :
    |(p.labelValue m N n s j:ℝ)| ≤ 2*|p.x j|+p.D+1 := by
  unfold labelValue
  split
  · exact (round_bd _ _).trans (add_le_add (p.prescribed_bound _ _) le_rfl)
  have hd : 0 < p.D := p.family.hd
  rw [Rat.cast_zero,abs_zero]
  positivity

theorem labels_estimate {m N n j : ℕ} {τ : ℝ}
    (hm : p.D+1 ≤ (m:ℝ)/8) (hn : p.modulus m * mesh n ≤ τ)
    (ht : p.modulus m * m * (1/2:ℝ)^N ≤ τ) (hj : p.includedAt m N j)
    {r s : Bits} (hrs : rank r (2*N^2) = rank s (2*N^2)) :
    |(p.labelValue m N n s j:ℝ)| ≤ (m:ℝ)/2 ∧
    |p.family.tests.V r j| ≤ (m:ℝ)/2 ∧
    p.modulus m * |(p.labelValue m N n s j:ℝ)-p.family.tests.V r j| ≤ 2*τ := by
  refine ⟨by linarith [p.labels_bound m N n s j,hj.2,abs_nonneg (p.x j)],
    by linarith [p.prescribed_bound r j,hj.2,abs_nonneg (p.x j)],?_⟩
  have hp : 0 ≤ p.modulus m := zero_le_one.trans (p.modulus_one m)
  have h0 := square_error ((rank_trunc s (2*N^2)).trans hrs.symm) hj.1 true
  have ha : p.family.tests.A j ≤ (m:ℝ)/2 := by
    change 2*|p.x j|+p.D ≤ (m:ℝ)/2
    linarith [hj.2,abs_nonneg (p.x j)]
  have h1 : |p.family.tests.V (trunc (2*N^2) s) j-p.family.tests.V r j| ≤ (m:ℝ)*(1/2:ℝ)^N := by
    rw [Tests.V,Tests.V,← mul_sub,abs_mul,abs_of_pos (p.family.tests.pos j)]
    exact (mul_le_mul ha h0 (abs_nonneg _) (by positivity)).trans (by linarith)
  rw [labelValue,if_pos hj]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((abs_sub_le _ _ _).trans (add_le_add (down_error _ _) h1)) hp)
  linarith only [hn,ht]

theorem edits_null (m N n : ℕ) (s : Bits) (S : ℝ → ℝ) :
    p.edited m N n s S =ᵐ[p.source] S := by
  have h : ∀ᵐ x ∂p.source, x ∉ range p.x := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using (countable_range p.x).measure_zero p.source
  filter_upwards [h] with x hx
  exact write_out _ _ _ (fun j _ he => hx ⟨j,he.symm⟩)

theorem edited_table {m N n : ℕ} {τ : ℝ} {r s : Bits} {A S d : ℝ → ℝ}
    (hp : p.rationalStates) (ha : p.StateData m τ r d A S) (hd : Observation p.σ m N τ r d) :
    RationalStep (p.edited m N n s S) ∧ Admissible p.source (p.edited m N n s S) d ∧
    p.cost (p.edited m N n s S) d = p.cost S d ∧
    (∀ x, |p.edited m N n s S x| ≤ 2*|x|+(p.D+1/p.k+1)) ∧
    ∀ x : ℝ, |x| ≤ (m:ℝ)/8 → p.missed N x → p.gap r x (p.edited m N n s S x) ≤ 9*τ := by
  have hf : RationalStep (p.edited m N n s S) := write_table hp _ ha.finite.1 _
  have hk := p.hk
  have hs := p.hs
  have hD : 0 < p.D := p.family.hd
  have hu : ∀ x, |p.edited m N n s S x| ≤ 2*|x|+(p.D+1/p.k+1) := by
    apply write_growth
    · intro x
      linarith [ha.growth x]
    intro j
    linarith [p.labels_bound m N n s j,show 0 < 1/p.k by positivity]
  refine ⟨hf,?_,?_,hu,?_⟩
  · apply p.growth_admissible hf.meas hd.rational.meas
      (show 0 ≤ p.D+1/p.k+1+2*(p.σ+1) by positivity)
    · intro x; linarith [hu x]
    intro y; linarith [hd.growth y,show 0 < 1/p.k by positivity]
  · exact same_cost (same_of_ae hf.meas hd.rational.meas ha.finite.1.meas
      hd.rational.meas (p.edits_null _ _ _ _ _) Filter.EventuallyEq.rfl) _
  intro x hx he
  rw [edited,write_out _ _ _ he]
  exact (ha.small _ hx).2.2
end Wits.Gaussian.Parameters

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionBins

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

variable {N i : ℕ} {A x : ℝ} {f : ℝ → ℝ}
def history (N : ℕ) (A : ℝ) (f : ℝ → ℝ) (i : ℕ) := insert (-A) (f '' before N i)
def past (N : ℕ) (A : ℝ) (f : ℝ → ℝ) (i : ℕ) := sSup (history N A f i)
theorem past_bd (hf : ∀ x, |f x| ≤ A) (N i : ℕ) :
    -A ≤ past N A f i ∧ past N A f i ≤ A := by
  have hh : A ∈ upperBounds (history N A f i) := by
    rintro w (rfl|⟨z,_,rfl⟩)
    · linarith [abs_nonneg (f 0),hf 0]
    exact (abs_le.mp (hf z)).2
  exact ⟨le_csSup ⟨_,hh⟩ (mem_insert _ _),csSup_le (insert_nonempty _ _) (fun _ h => hh h)⟩
theorem bracket (hm : Monotone f) (hf : ∀ x, |f x| ≤ A) (hx : x ∈ cell N i) :
    past N A f i ≤ f x ∧ f x ≤ past N A f (i+1) := by
  constructor
  · apply csSup_le (insert_nonempty _ _)
    rintro y (rfl|⟨z,hz,rfl⟩)
    · exact (abs_le.mp (hf _)).1
    apply hm
    apply le_of_not_gt
    intro h
    exact hx.2 ((mul_le_mul_of_nonneg_left (F_strict.monotone h.le) (Nat.cast_nonneg N)).trans_lt hz)
  apply le_csSup _ (mem_insert_of_mem _ (mem_image_of_mem f hx.1))
  refine ⟨A,?_⟩
  rintro w (rfl|⟨z,_,rfl⟩)
  · linarith [abs_nonneg (f 0),hf 0]
  exact (abs_le.mp (hf z)).2

theorem step_sum {r : ℝ} (hr : 0 ≤ r) (hf : ∀ x, |f x| ≤ A)
    {g : ℝ → ℝ} (hg : Integrable g noise) (hN : 0 < N)
    (he : ∀ i < N, (∫ x in cell N i, g x ∂noise) ≤ r*(past N A f (i+1)-past N A f i)) :
    (∫ x, g x ∂noise) ≤ r*(2*A) := by
  rw [cell_sum hN hg]
  apply (Finset.sum_le_sum (s := Finset.range N) (fun i hi => he i (Finset.mem_range.mp hi))).trans
  rw [← Finset.mul_sum,Finset.sum_range_sub]
  apply mul_le_mul_of_nonneg_left _ hr
  linarith only [(past_bd hf N 0).1,(past_bd hf N N).2]

end Wits.Gaussian.Resolution

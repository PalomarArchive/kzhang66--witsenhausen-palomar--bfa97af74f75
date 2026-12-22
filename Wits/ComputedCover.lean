/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CoverProgram

@[expose] public section
/- State the covering result directly in terms of the executable list.
   Its size estimate counts words, not operations on integers. -/
namespace Wits.Gaussian.Quad
open Search Grid Cutoff Parameters
set_option maxHeartbeats 1600000
variable (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k) (hs : (σ:ℝ) = p.σ)
include hk hs in
theorem cover_program_size (hp : 0 < σ) :
    ∃ C D : ℕ, ∀ b : ℕ, 1 ≤ b →
      let q := coverIndex k hp b
      b ≤ q+1 ∧ q+1 ≤ C*b ∧
      (∑ i ∈ Finset.range (q+1), (Machine.words (widthQ k hp i)).card) ≤ (2:ℕ)^(D*b^2) := by
  obtain ⟨C,hC⟩ := index_linear k hp
  let w := schedule p hk hs hp
  refine ⟨C,(1+2*(100*w.A)^2)*C^2,?_⟩
  intro b hb
  obtain ⟨h1,h2⟩ := hC b hb
  refine ⟨h1,h2,((outputQ p hk hs hp).description_count (coverIndex k hp b)).trans ?_⟩
  rw [mul_assoc _ (C^2),← mul_pow]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))

include hk hs in
theorem theorem_4_5_rational_list (hp : 0 < σ) (b : ℕ) (T d : ℝ → ℝ)
    (ht : Admissible p.source T d) (ho : p.cost T d = p.optimum) :
    ∃ v ∈ coverList k hp b,
      let s := Machine.bits v
      let q := coverIndex k hp b
      let m := cutoffQ k hp q
      let S := signalReal p k σ q m s
      let h := receiveReal σ q m s
      RationalStep S ∧ RationalStep h ∧ Admissible p.source S h ∧
      p.cost S h ≤ p.optimum + 4*η q ∧ p.act S h T d < (1/2:ℝ)^b ∧
      ∀ x y : ℚ, (gridFirst k σ q m s x:ℝ) = S x ∧ (gridSecond σ q m s y:ℝ) = h y := by
  have h := action_program p hk hs hp b T d ht ho
  rw [inputs_exact] at h
  obtain ⟨v,hv,h1,h2,h3,h4,h5⟩ := h
  exact ⟨v,hv,h1,h2,h3,h4,h5,read_grid p hk hs _ _ _⟩
end Wits.Gaussian.Quad

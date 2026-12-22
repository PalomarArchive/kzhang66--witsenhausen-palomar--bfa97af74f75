/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SizeCells
public import Wits.OracleCover

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Complexity
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

def visits (σ : ℚ) (rad width : ℕ → ℕ) (q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (q+1), 2^(width j)*triples σ j (rad j)

theorem cumulative {p : Parameters} (w : p.Plan) {σ : ℚ} (hs : 0 < σ) :
    ∃ C : ℕ, ∀ q, visits σ w.m w.width q ≤ 2^(C*(q+1)^2) := by
  obtain ⟨C,hC⟩ := grid_count (m := w.m) w.linear hs
  refine ⟨1+2*(100*w.A)^2+C,?_⟩
  intro q
  unfold visits
  rw [add_mul,pow_add]
  apply le_trans _ (Nat.mul_le_mul_right _ (w.descriptions q))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ ((hC j).trans ?_)
  have hj' : j+1 ≤ q+1 := Finset.mem_range.mp hj
  gcongr <;> norm_num
  nlinarith

theorem real_total (a : Oracle.Plant) :
    ∃ C : ℕ, ∀ q, visits (Oracle.size a.s) (Oracle.rad a) (Oracle.width a) q ≤
      2^(C*(q+1)^2) := by
  obtain ⟨p,h⟩ := Oracle.has_model a
  exact cumulative (Oracle.plan h) (Oracle.size_pos _)

theorem list_total (a : Oracle.Plant) :
    ∃ C : ℕ, ∀ b : ℕ, 1 ≤ b →
      visits (Oracle.size a.s) (Oracle.rad a) (Oracle.width a) (Oracle.stage a b) ≤
        2^(C*b^2) := by
  obtain ⟨C,hC⟩ := real_total a
  obtain ⟨D,hD⟩ := Oracle.stage_linear a
  refine ⟨C*D^2,?_⟩
  intro b hb
  apply (hC _).trans
  rw [mul_assoc,← mul_pow]
  gcongr
  · exact (hD b hb).2

end Wits.Gaussian.Complexity

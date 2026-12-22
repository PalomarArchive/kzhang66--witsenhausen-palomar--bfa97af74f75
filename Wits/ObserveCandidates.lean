/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveMatch

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000
variable {p : Parameters} {S T h d : ℝ → ℝ}

open Search
variable {w : p.Plan} (a : w.Output)

theorem candidate {n : ℕ} {v : Machine.Word (a.e.width n)} (hv : v ∈ Machine.survivors n (a.scores n)) :
    Admissible p.source (a.S n (Machine.bits v)) (a.h n (Machine.bits v)) ∧
    delta p (a.S n (Machine.bits v)) (a.h n (Machine.bits v)) ≤ 4*η n := by
  have ha := a.approximation.adm n (Machine.bits v)
  have hc := a.cost n (Machine.bits v)
  have hh := (Machine.survives_iff (a.rational_input n) v).mp hv
  have hz := (p.score_bounds a.e a.obj n).1
  unfold via at ha hc
  rw [Machine.trunc_bits v] at ha hc
  refine ⟨ha,?_⟩
  unfold delta
  change a.e.scoreAt n (Machine.bits v) ≤ a.e.z n + 3*η n at hh
  linarith

def cover_bits (s : Sizes) (q : ℕ) := bits s q+2+idx s q

theorem cost_target {s : Sizes} {q n : ℕ} (hn : cover_bits s q ≤ n+1) :
    4*η n ≤ (cost_limit s:ℝ)*(1/2:ℝ)^(4*q) := by
  have hz : idx s q ≤ n+2 := by unfold cover_bits at hn;omega
  unfold cost_limit
  push_cast
  rw [←pow_add,η,show n+4 = (n+2)+2 by omega,pow_add]
  exact le_trans (le_of_eq (by ring) : (4:ℝ)*((1/2:ℝ)^(n+2)*(1/2:ℝ)^2) ≤
     (1/2:ℝ)^(n+2)) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hz)

theorem density_target (s : Sizes) (q : ℕ) :
    (1/2:ℝ)^(cover_bits s q) ≤ (tolerance s q:ℝ)/4 := by
  rw [(controls_tol s q).2]
  apply le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (show bits s q+2 ≤ cover_bits s q by unfold cover_bits;omega))
  rw [pow_add];exact le_of_eq (by ring)

theorem measured {A B x y t : ℝ} (ha : |A-x| ≤ t/8) (hb : |B-y| ≤ t/8) :
    (|x-y| ≤ t/4 → |A-B| ≤ t/2) ∧ (|A-B| ≤ t/2 → |x-y| ≤ t) := by
  simp only [abs_le] at *
  constructor <;> intro h <;> constructor <;> linarith

end Wits.Gaussian.Observe

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.JointScheme

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
namespace Family
open Branch
variable {ι : Type} [Fintype ι] [Nonempty ι] {p : Parameters} {T : ℝ → ℝ} (G : Family ι p T)

include G in
omit [Fintype ι] in
theorem original : Measurable T ∧ Integrable (fun x => T x^2) p.source ∧
    Admissible p.source T (p.fit T) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  simpa only [G.common] using And.intro (G.H i).meas (And.intro (G.H i).moment (G.H i).adm)

omit [Fintype ι] [Nonempty ι] in
theorem local_adm (i : ι) (n : ℕ) : Admissible p.source (G.U i n) (p.fit T) := by
  simpa only [G.common] using (G.H i).pin_adm (G.proj i n)

theorem joined_adm (n : ℕ) : Admissible p.source (G.join n) (p.fit T) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h0 := G.original
  have hm : Measurable (G.join n) := h0.1.add
    (Finset.measurable_sum _ fun j _ => (G.local_adm j n).sig.sub h0.1)
  have hh : (fun x => G.join n x ^ 2) = fun x => T x ^ 2 + ∑ j, (G.U j n x ^ 2 - T x ^ 2) := by
    ext x
    have he : G.join n x ^ 2 - T x ^ 2 = ∑ j, (G.U j n x ^ 2 - T x ^ 2) :=
      G.sum_rule n (fun _ u => u^2) x
    linarith only [he]
  have hi : Integrable (fun x => G.join n x ^ 2) p.source := by
    rw [hh]
    exact h0.2.1.add (integrable_finsetSum _ fun j _ =>
      ((G.H j).pin_moment (G.proj j n)).sub h0.2.1)
  simpa only [G.common] using (G.H i).admissible hm hi

theorem joined_cost (n : ℕ) : p.cost (G.join n) (p.fit T) - reduced p T =
    ∑ i, (p.cost (G.U i n) (p.fit T)-reduced p T) := by
  have ht := G.original.2.2
  have hp := G.joined_adm n
  let F := row (p.k^2) (R (p.fit T))
  have hi := row_int ht (p.k^2)
  have h : (fun x => F x (G.join n x)-F x (T x)) =
      fun x => ∑ i, (F x (G.U i n x)-F x (T x)) := funext (G.sum_rule n F)
  have hj (i : ι) (_ : i ∈ Finset.univ) : Integrable (fun x => F x (G.U i n x)-F x (T x)) p.source :=
    (row_int (G.local_adm i n) _).sub hi
  unfold reduced cost
  rw [J_row hp,J_row ht,← integral_sub (row_int hp _) hi,h,
    integral_finsetSum _ hj]
  apply Finset.sum_congr rfl
  intro i _
  unfold F
  rw [integral_sub (row_int (G.local_adm i n) (p.k^2)) hi,J_row (G.local_adm i n)]
end Family
end Wits.Gaussian.Spline

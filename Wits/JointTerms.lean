/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.JointGlued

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

theorem joined_numerator (n : ℕ) (y : ℝ) :
    numerator p.source G.region (G.join n) T (p.fit T) y =
      ∑ i, numerator p.source (G.D i) (G.U i n) T (p.fit T) y := by
  have hi := ((psi_at p.source (G.joined_adm n).sig (p.fit T) y).1.sub
    (psi_at p.source G.original.1 (p.fit T) y).1)
  change Integrable (fun x => psi (p.fit T) y (G.join n x) - psi (p.fit T) y (T x)) p.source at hi
  unfold numerator region
  rw [integral_iUnion_fintype (s := G.D) (fun i => measurableSet_Icc) G.sep
    (fun i => hi.integrableOn)]
  apply Finset.sum_congr rfl
  intro i _
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  rw [G.inside i n hx]

def rate (q : ℕ) (i : ι) :=
  ∃ C > 0, ∀ᶠ n in atTop, (∀ x ∈ G.D i, |G.U i n x| ≤ C) ∧ ∀ y,
    |numerator p.source (G.D i) (G.U i n) T (p.fit T) y| ≤ majorant C y/(G.L i n:ℝ)^q

omit [Fintype ι] [Nonempty ι] in
theorem pinned_rate (i : ι) : G.rate 3 i := by
  unfold rate D
  simpa only [G.common] using pin_numerator_rate (G.ends i) (G.growth i) (G.grade i) (G.proj i)

omit [Fintype ι] [Nonempty ι] in
theorem free_rate (he : ∀ i, G.E i = ∅) (i : ι) : G.rate 4 i := by
  have hp (n : ℕ) : (G.H i).projects (G.M i n) (G.U i n) := by
    have h := G.proj i n
    exact ⟨h.1,h.2.1,fun V hV => h.2.2.2 V hV (by simp [he])⟩
  unfold rate D
  simpa only [G.common] using numerator_rate (G.growth i) (G.grade i) hp

end Family
end Wits.Gaussian.Spline

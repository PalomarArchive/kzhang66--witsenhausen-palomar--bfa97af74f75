/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffZoom

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

theorem all_cells (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    {Q : ℕ → ℕ → Prop}
    (h : ∀ (k r : ℕ → ℕ) (x : ℝ), Tendsto k atTop atTop →
      H.Zoom (L := L ∘ k) (fun n => M (k n)) r x → ∀ᶠ n in atTop, Q (k n) (r n)) :
    ∀ᶠ n in atTop, ∀ i < L n, Q n i := by
  by_contra hn
  have hf := not_eventually.mp hn
  have hh : ∀ n : ℕ, ∃ m ≥ n, ∃ i < L m, ¬ Q m i := by
    intro n
    obtain ⟨m,hm,hml⟩ := (hf.and_eventually (eventually_ge_atTop n)).exists
    push_neg at hm
    exact ⟨m,hml,hm⟩
  choose k hk s hs hd using hh
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨x,hx,j,hj,he⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => (M (k n)).edge (s n)) (fun n => (M _).node (hs n).le)
  have ht' := ht.comp hj.tendsto_atTop
  obtain ⟨i,hi⟩ := (h (k ∘ j) (s ∘ j) x ht'
    ⟨hl.comp ht',fun _ => hg _,fun _ => hs _,hx,he⟩).exists
  exact hd _ hi

def side (d : Bool) (z : ℝ) := if d then hat 1 z else 1-hat 1 z
def difference (d : Bool) (z : ℝ) := side d z^2 - side d z*(1-side d z)
theorem side_cont (d : Bool) : Continuous (side d) := by
  unfold side hat
  cases d <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
theorem difference_cont (d : Bool) : Continuous (difference d) :=
  ((side_cont d).pow 2).sub ((side_cont d).mul (continuous_const.sub (side_cont d)))
theorem side_zero (c : ℝ) (d : Bool) : avg (fun z => res 1 c z*side d z) = 0 := by
  have hh : side d = fun z => 1/2+(if d then (1:ℝ) else -1)*z := by
    ext z
    cases d <;> simp only [side,hat,Bool.false_eq_true,↓reduceIte] <;> ring
  rw [hh]
  exact cell_orthogonal ..
theorem difference_avg (d : Bool) : avg (difference d) = 1/6 := by
  have hs := (mass 1 one_pos)
  have h1 : avg (fun z => side d z^2) = 1/3 := by
    cases d
    · exact hs.2.1
    · exact hs.1
  have h2 : avg (fun z => side d z*(1-side d z)) = 1/6 := by
    have he : (fun z => side d z*(1-side d z)) = fun z => hat 1 z*(1-hat 1 z) := by
      ext z
      cases d <;> simp only [side,Bool.false_eq_true,↓reduceIte]
      ring
    rw [he]
    exact hs.2.2
  unfold avg at *
  unfold difference
  rw [intervalIntegral.integral_sub ((side_cont d).fun_pow 2 |>.intervalIntegrable _ _)
    (((side_cont d).fun_mul (continuous_const.fun_sub (side_cont d))).intervalIntegrable _ _),h1,h2]
  norm_num
end Branch

end Wits.Gaussian.Spline.Off

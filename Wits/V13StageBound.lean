/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13StageChannel

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Expansion
open Parameters Wide TableBound Transfer Stage Trace Gain
open Real (log exp)
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
variable {p : Parameters} {w x y a b d c u v t s k r h z η : ℝ} {T S : ℝ → ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
theorem centered_upper (p : Parameters) (hd : 0 < d) :
    p.optimum ≤ p.k^2*Fin.M p d + riskCap d := by
  obtain ⟨ha,hb⟩ := channel_any p hd (grid_fixed d (1/2)) (effort_int hd (1/2))
    (Fin.center_membership _)
  apply (cost_lower p.Kpos ha).trans
  unfold Fin.M
  simp_rw [Fin.nearest hd,sq_abs]
  exact hb

def clipped (p : Parameters) (d t : ℝ) := Fin.send d (Fin.size p d t*d)

theorem clipped_upper (p : Parameters) (hd : 0 < d) (ht : 0 < t) :
    let S := clipped p d t
    Admissible p.source S (p.fit S) ∧
    p.cost S (p.fit S)/p.k^2 ≤ Fin.M p d+t/2 + riskCap d/p.k^2 := by
  intro S
  let n := Fin.size p d t
  obtain ⟨ha,he,_⟩ := Fin.clipped_total p n hd
  have hj : (n:ℝ)*d ∈ Fin.grid d := ⟨n,by push_cast;ring⟩
  obtain ⟨hS,hb⟩ := channel_any p hd ha.sig ha.effort (Fin.clipped_grid hj)
  have hh : p.cost S (p.fit S) ≤ p.cost S (channel d (1/2)) := refit p.source_moment.1 hS _
  refine ⟨?_,(div_le_div_of_nonneg_right (hh.trans hb) p.Kpos.le).trans ?_⟩
  · exact fitted_admissible p.source_moment.1 ha
  rw [add_div,mul_div_cancel_left₀ _ p.Kpos.ne']
  exact add_le_add (he.trans (add_le_add le_rfl (Fin.size_cost p hd ht))) le_rfl

theorem finite_alphabet (p : Parameters) (hd : 0 < d) (t : ℝ) :
    (Set.range (clipped p d t)).Finite := by
  let n := Fin.size p d t
  apply ((finite_Icc (-(n:ℤ)) (n:ℤ)).image (fun j : ℤ => d*(j:ℝ))).subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨j,h1,h2,h3,_⟩ := Fin.finite_grid hd n x
  exact ⟨j,⟨h1,h2⟩,h3.symm⟩
end Wits.Gaussian.V13.Expansion

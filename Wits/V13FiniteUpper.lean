/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideNormalize

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

def grid (w : ℝ) := Set.range (fun n : ℤ => w*(n:ℝ))

def M (p : Parameters) (w : ℝ) :=
  ∫ x, (infDist x (grid w))^2 ∂p.source

theorem nearest (hw : 0 < w) (x : ℝ) :
    infDist x (grid w) = |lattice w (1/2) x - x| := by
  let n : ℤ := ⌊x/w+1/2⌋
  have he : lattice w (1/2) x = w*(n:ℝ) := by
    unfold lattice n
    ring
  rw [he]
  have hmem : w*(n:ℝ) ∈ grid w := ⟨n,rfl⟩
  have hh := half_width hw (1/2) x
  rw [he] at hh
  apply le_antisymm
  · rw [abs_sub_comm,← Real.dist_eq]
    exact infDist_le_dist_of_mem hmem
  apply (le_infDist ⟨_,hmem⟩).mpr
  rintro _ ⟨m,rfl⟩
  rw [Real.dist_eq]
  rcases lt_trichotomy m n with hm|hm|hm
  · have hc : (m:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast Int.add_one_le_of_lt hm
    exact hh.trans ((show w/2 ≤ x-w*(m:ℝ) by
      linarith [(abs_le.mp hh).2,mul_le_mul_of_nonneg_left hc hw.le]).trans (le_abs_self _))
  · rw [hm,abs_sub_comm]
  · have hc : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast Int.add_one_le_of_lt hm
    exact hh.trans ((show w/2 ≤ -(x-w*(m:ℝ)) by
      linarith [(abs_le.mp hh).1,mul_le_mul_of_nonneg_left hc hw.le]).trans (neg_le_abs _))

theorem finite_upper (p : Parameters) (hw : 0 < w) :
    p.optimum/p.k^2 ≤ min (p.σ^2) (M p w + 8*((w/2)*bell (w/2)+TableBound.Q (w/2))/p.k^2) := by
  apply le_min
  · rw [div_le_iff₀ p.Kpos,mul_comm]
    exact (cost_lower p.Kpos p.zero_policy.1).trans_eq p.zero_policy.2
  let S := lattice w (1/2)
  obtain ⟨hi,hr⟩ := estimation p.source hw (1/2)
  have ha : Admissible p.source S S :=
    ⟨grid_fixed _ _,grid_fixed _ _,effort_int hw _,hi⟩
  have hm : (∫ x, (S x-x)^2 ∂p.source) = M p w := by
    unfold M S
    simp_rw [nearest hw,sq_abs]
  apply (div_le_iff₀ p.Kpos).mpr
  apply (cost_lower p.Kpos ha).trans
  unfold J
  rw [hm,add_mul,div_mul_cancel₀ _ p.Kpos.ne',mul_comm (M p w)]
  exact add_le_add le_rfl hr
end Wits.Gaussian.V13.Fin

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteCentered

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

def bound (b x : ℝ) := max (-b) (min b x)
def send (w b x : ℝ) := bound b (lattice w (1/2) x)

theorem bound_abs (hb : 0 ≤ b) (x : ℝ) : |bound b x| ≤ b := by
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem nearer (hu : |u| ≤ b) (x : ℝ) : |bound b x-u| ≤ |x-u| := by
  obtain ⟨h1,h2⟩ := abs_le.mp hu
  apply abs_le.mpr
  constructor
  · have hh : u-|x-u| ≤ bound b x := by
      apply le_max_of_le_right
      exact le_min (by linarith [abs_nonneg (x-u)]) (by linarith [neg_le_abs (x-u)])
    linarith
  have hh : bound b x ≤ |x-u|+u := by
    apply max_le
    · linarith [abs_nonneg (x-u)]
    exact (min_le_right _ _).trans (by linarith [le_abs_self (x-u)])
  linarith

theorem clipped_grid (hb : b ∈ grid w) (x : ℝ) : send w b x ∈ grid w := by
  have hh : -b ∈ grid w := by
    obtain ⟨n,rfl⟩ := hb
    exact ⟨-n,by simp⟩
  unfold send bound
  rcases le_total (min b (lattice w (1/2) x)) (-b) with h|h
  · rwa [max_eq_left h]
  rw [max_eq_right h]
  rcases le_total b (lattice w (1/2) x) with h1|h1
  · rwa [min_eq_left h1]
  rw [min_eq_right h1]
  exact center_membership _ _

theorem finite_grid (hw : 0 < w) (n : ℕ) (x : ℝ) :
    ∃ j : ℤ, -(n:ℤ) ≤ j ∧ j ≤ (n:ℤ) ∧ send w (n*w) x = w*j ∧
      ∀ m : ℤ, -(n:ℤ) ≤ m → m ≤ (n:ℤ) → |send w (n*w) x-x| ≤ |x-w*m| := by
  have hb : (n:ℝ)*w ∈ grid w := ⟨n,by push_cast;ring⟩
  obtain ⟨j,hj⟩ := clipped_grid hb x
  have hh : |send w (n*w) x| ≤ n*w := bound_abs (by positivity) _
  rw [← hj,abs_mul,abs_of_pos hw,mul_comm (n:ℝ)] at hh
  obtain ⟨h1,h2⟩ := abs_le.mp (le_of_mul_le_mul_left hh hw)
  refine ⟨j,by exact_mod_cast h1,by exact_mod_cast h2,hj.symm,?_⟩
  intro m hm hm'
  have hl : |w*(m:ℝ)| ≤ n*w := by
    rw [abs_mul,abs_of_pos hw,mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by exact_mod_cast hm,by exact_mod_cast hm'⟩) hw.le
  by_cases hx : |x| ≤ (n:ℝ)*w
  · exact (nearer hx _).trans (near_best hw (show w*(m:ℝ) ∈ grid w from ⟨m,rfl⟩) _)
  have hg := near_best hw hb x
  have hn := near_best hw (show -(n*w:ℝ) ∈ grid w from ⟨-(n:ℤ),by push_cast;ring⟩) x
  unfold send bound
  rcases lt_or_gt_of_ne (show x ≠ 0 by intro he;apply hx;rw [he,abs_zero];positivity) with hx'|hx'
  · rw [abs_of_neg hx'] at hx
    rw [abs_of_neg (show x - -(n*w:ℝ) < 0 by linarith)] at hn
    rw [max_eq_left ((min_le_right _ _).trans (by linarith [le_abs_self (lattice w (1/2) x-x)]))]
    exact abs_le.mpr ⟨by linarith [abs_nonneg (x-w*m)],by linarith [(abs_le.mp hl).1,neg_le_abs (x-w*m)]⟩
  rw [abs_of_pos hx'] at hx
  rw [abs_of_pos (show 0 < x - n*w by linarith)] at hg
  rw [min_eq_left (by linarith [neg_le_abs (lattice w (1/2) x-x)] :
      (n:ℝ)*w ≤ lattice w (1/2) x),max_eq_right (by linarith [abs_nonneg (w*m)])]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hl).2,le_abs_self (x-w*m)],by linarith [abs_nonneg (x-w*m)]⟩
end Wits.Gaussian.V13.Fin

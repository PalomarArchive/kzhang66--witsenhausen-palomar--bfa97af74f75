/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffMargin

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable (H : Branch p a b) {M : Mesh a b n}

def tip (x y : ℝ) : ℝ := if y = x then 1 else 0
def nodeTest (M : Mesh a b n) (x : ℝ) := M.line (tip x)
def incident (M : Mesh a b n) (i : ℕ) (x : ℝ) :=
  M.edge i = x ∨ M.edge (i+1) = x

theorem side_bounds (s : Bool) (hz : z ∈ zone) : 0 ≤ side s z ∧ side s z ≤ 1 := by
  cases s <;> simp only [side,hat,Bool.false_eq_true,↓reduceIte] <;>
    constructor <;> linarith [hz.1,hz.2]
theorem tip_formula (hi : i < n) (hz : z ∈ zone) :
    nodeTest M x (M.atZ i z) = blend (tip x (M.edge i)) (tip x (M.edge (i+1))) (z+1/2) := by
  unfold nodeTest
  rw [M.z_eq,M.line_cell _ hi ⟨by linarith [hz.1],by linarith [hz.2]⟩]

theorem opposite (hi : i < n) (hx : incident M i x)
    (hm : ∀ j ≤ n, |H.shift n P (M.edge j)| ≤ |H.shift n P x|) :
    ∃ s : Bool, ∃ y : ℝ, |y| ≤ |H.shift n P x| ∧ ∀ z ∈ zone,
      nodeTest M x (M.atZ i z) = side s z ∧
      blend (H.shift n P (M.edge i)) (H.shift n P (M.edge (i+1))) (z+1/2) =
        side s z*H.shift n P x + (1-side s z)*y := by
  rcases hx with rfl|rfl
  · refine ⟨false,_,hm (i+1) hi,?_⟩
    intro z hz
    rw [tip_formula hi hz]
    simp only [tip,if_pos rfl,if_neg (M.inc _ hi).ne',side,hat,Bool.false_eq_true,↓reduceIte]
    unfold blend
    constructor <;> ring
  refine ⟨true,_,hm i hi.le,?_⟩
  intro z hz
  rw [tip_formula hi hz]
  simp only [tip,if_pos rfl,if_neg (M.inc _ hi).ne,side,hat,↓reduceIte]
  unfold blend
  constructor <;> ring

theorem local_row {w g d : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hy : |y| ≤ |x|) :
    x*(w*(g*d)) + x^2*(w*(d^2-d*(1-d))) ≤
      x*(w*(g+(d*x+(1-d)*y))*d) := by
  have h : 0 ≤ x^2+x*y := by
    have hu := mul_le_mul_of_nonneg_left hy (abs_nonneg x)
    rw [← abs_mul,← sq,sq_abs] at hu
    linarith only [neg_le_abs (x*y),hu]
  linarith only [mul_nonneg (mul_nonneg hw (mul_nonneg hd (sub_nonneg.mpr hd'))) h]
theorem margin_pos {d g : ℝ} (hc : 0 < c) (hb : c ≤ |x|) (hd : |g| < c*d) :
    0 < x*g+x^2*d := by
  have hp : 0 < d := pos_of_mul_pos_right ((abs_nonneg _).trans_lt hd) hc.le
  have hg := mul_lt_mul_of_pos_left hd (hc.trans_le hb)
  rw [← abs_mul] at hg
  have h := mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg x) hp.le)
  linarith only [hg,h,neg_le_abs (x*g),congrArg (fun z => z*d) (sq_abs x)]
end Branch

end Wits.Gaussian.Spline.Off

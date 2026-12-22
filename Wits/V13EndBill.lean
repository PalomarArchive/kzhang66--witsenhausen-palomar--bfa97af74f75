/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13MeshInterval
public import Wits.V13AlgoLipschitz

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}
open Knots Knots.Algo Oracle
variable {a : Plant} {q : ℕ} {x y u v l r M z : ℝ} {A B : ℝ → ℝ}
open TableBound
variable {L : ℚ} {x' y' u' v' : ℝ}

def billTop (a : Plant) (L : ℚ) :=
  (Oracle.size a.k)^2*(2*L)^2 + 40*(L^2+1+(stageLimit a)^2)

theorem bill_top (h : Matches a p) (q : ℕ) (hx : |x| ≤ L) (hu : |u| ≤ L) :
    |Knots.bill p ((output h).U q) x u| ≤ billTop a L := by
  have hd : |u-x| ≤ 2*(L:ℝ) := by linarith [abs_sub u x]
  have he := pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hg := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hk := pow_le_pow_left₀ p.hk.le (Oracle.hk h) 2
  rw [sq_abs] at he hg
  rw [Knots.bill,row,abs_of_nonneg (add_nonneg (mul_nonneg p.Kpos.le (sq_nonneg _)) (R_nn _ _)),billTop]
  push_cast
  exact add_le_add (mul_le_mul hk he (sq_nonneg _) (sq_nonneg _))
    ((risk_upper (fit_size h q) u).trans (by gcongr))

theorem joint_bill (h : Matches a p) (q : ℕ) (hx : |x| ≤ L) (hy : |y| ≤ L)
    (hu : |u| ≤ L) (hv : |v| ≤ L) :
    |Knots.bill p ((output h).U q) x u - Knots.bill p ((output h).U q) y v| ≤
    (lipTop a (8*L):ℝ) * (|x-y|+|u-v|) := by
  have hL := (abs_nonneg _).trans hx
  have hm : (0:ℝ) ≤ ((8*L:ℚ):ℝ) := by push_cast;positivity
  have hs : (0:ℝ) ≤ stageLimit a := by exact_mod_cast (stageLimit_pos a).le
  have h₁ : |x| ≤ ((8*L:ℚ):ℝ)/8 := by push_cast;linarith
  have h₂ : |y| ≤ ((8*L:ℚ):ℝ)/8 := by push_cast;linarith
  have h₃ : |u| ≤ ((8*L:ℚ):ℝ)/2 := by push_cast;linarith
  have h₄ : |v| ≤ ((8*L:ℚ):ℝ)/2 := by push_cast;linarith
  have hf := Cutoff.row_state p.Kpos.le hm hs h₁ h₂ h₃ (p.fit ((output h).U q))
  have hg := Cutoff.row_signal p.Kpos.le hm hs h₂ h₃ h₄ (fitted_cont h q)
    (fun z => (fit_size h q z).trans (by linarith only [hs]))
  apply (abs_sub_le _ (Knots.bill p ((output h).U q) y u) _).trans
  apply (add_le_add hf hg).trans
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_right (lipTop_bound h (by exact_mod_cast hm))
    (add_nonneg (abs_nonneg _) (abs_nonneg _))

end Wits.Gaussian.V13.Design.Mesh

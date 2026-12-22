/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndRule
public import Wits.V13DesignEndpoints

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

def powerCut (a : Plant) (H : ℕ) := ⌈(H:ℚ)^2*(peak a)^2⌉₊

def heightCost (a : Plant) (H : ℕ) : ℚ :=
  3^(powerCut a H) * ((H:ℚ)^2 + ((2+stageLimit a)*(base a.k a.hk)⁻¹)^2)

def heightBox (a : Plant) (H : ℕ) := H + 2*(⌈heightCost a H⌉₊+1) + 1

theorem height_ge (a : Plant) (H : ℕ) : H ≤ heightBox a H := by
  rw [heightBox]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem cast_ceil (v : ℚ) : (v:ℝ) ≤ (⌈v⌉₊:ℝ) := by
  have hh := Rat.cast_le (K := ℝ) |>.mpr (Nat.le_ceil v)
  rw [Rat.cast_natCast] at hh
  exact hh

theorem exp_bound (h : Matches a p) (H : ℕ) :
    Real.exp ((H:ℝ)^2/(2*p.σ^2)) ≤ (3:ℝ)^(powerCut a H) := by
  have hs := p.hs
  have hu : p.σ⁻¹ ≤ (peak a:ℝ) := by
    rw [peak,Rat.cast_inv]
    exact (inv_le_inv₀ p.hs (by exact_mod_cast base_pos _ _)).mpr (h.s.floor a.hs)
  have hv : (H:ℝ)^2*(peak a:ℝ)^2 ≤ (powerCut a H:ℝ) := by
    rw [powerCut]
    have hh := cast_ceil ((H:ℚ)^2*(peak a)^2)
    push_cast at hh
    exact hh
  have hc : (H:ℝ)^2/(2*p.σ^2) ≤ (powerCut a H:ℝ) := by
    refine le_trans (b := (H:ℝ)^2/p.σ^2) ?_ ?_
    · exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [sq_nonneg p.σ])
    rw [div_eq_mul_inv,←inv_pow]
    exact le_trans (by gcongr) hv
  apply (Real.exp_le_exp.mpr hc).trans
  rw [←mul_one ((powerCut a H):ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

theorem height_cost (h : Matches a p) (H : ℕ) :
    boxBound p H (Knots.size p) ≤ (heightCost a H:ℝ) := by
  have hk := p.hk
  have hs := p.hs
  have ht := Expansion.positive p (H:ℝ)
  have hr : dens p 0 = dens p H * Real.exp ((H:ℝ)^2/(2*p.σ^2)) := by
    simpa using Expansion.ratio p 0 (H:ℝ)
  have hi : 0 < (base a.k a.hk:ℝ) := by exact_mod_cast base_pos _ _
  have hd := (inv_le_inv₀ hk hi).mpr (h.k.floor a.hk)
  have hv : Knots.size p ≤ (stageLimit a:ℝ) := by
    rw [Knots.size,stageLimit]
    push_cast
    simp only [one_div]
    exact add_le_add (by gcongr;exact Oracle.hs h) hd
  have hm : 0 ≤ Knots.size p := by unfold Knots.size;positivity
  have hs' : (0:ℝ) < stageLimit a := by exact_mod_cast stageLimit_pos a
  have hx := exp_bound h H
  rw [boxBound,hr,show dens p H * Real.exp ((H:ℝ)^2/(2*p.σ^2)) /
      (p.k^2*dens p H)*(p.k^2*(H:ℝ)^2+(2+Knots.size p)^2) =
      Real.exp ((H:ℝ)^2/(2*p.σ^2))*((H:ℝ)^2+((2+Knots.size p)*p.k⁻¹)^2) by
        field_simp]
  rw [heightCost]
  push_cast
  gcongr

end Wits.Gaussian.V13.Design.Mesh

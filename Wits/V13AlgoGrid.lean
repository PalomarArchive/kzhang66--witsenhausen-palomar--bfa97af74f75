/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoCells
public import Wits.V13AlgoSum

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

open Quad Grid Cutoff

abbrev Bin := ℤ × ℤ

def tiles (n : ℕ) := (labels n n).product (labels n n)

noncomputable def slab (n : ℕ) (i : Bin) : Set (ℝ × ℝ) :=
  slot 1 0 n i.1 ×ˢ slot 1 0 n i.2

noncomputable def index (n : ℕ) (t : ℝ × ℝ) := (label n t.1,label n t.2)

theorem slab_meas (n : ℕ) (i : Bin) : MeasurableSet (slab n i) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem slab_iff (n : ℕ) (i : Bin) (t : ℝ × ℝ) :
    t ∈ slab n i ↔ index n t = i := by
  simp only [slab,mem_prod,slot_iff (by norm_num : (0:ℚ)<1),Rat.cast_one,Rat.cast_zero,
    one_mul,add_zero,index,Prod.mk.injEq,Prod.ext_iff]

def gaussianMass (l u : ℚ) :=
  plus (cdf (lit u)) (neg (cdf (lit l)))

theorem gaussianMass_valid (l u : ℚ) (h : l ≤ u) :
    Valid (gaussianMass l u) (noise.real (Ico (l:ℝ) (u:ℝ))) := by
  rw [←prim_diff (by exact_mod_cast h : (l:ℝ) ≤ u),sub_eq_add_neg]
  exact (Oracle.const_ok u).cdf_ok.add (Oracle.const_ok l).cdf_ok.negated

def tileMass (a : Plant) (n : ℕ) (i : Bin) : Raw :=
  prod (unitMass a (wall 1 0 n i.1) (wall 1 0 n (i.1+1)))
    (gaussianMass (wall 1 0 n i.2) (wall 1 0 n (i.2+1)))

theorem tileMass_valid (h : Matches a p) (n : ℕ) (i : Bin) :
    Valid (tileMass a n i) ((p.source.prod noise).real (slab n i)) := by
  rw [Measure.real,slab,Measure.prod_prod,ENNReal.toReal_mul]
  exact (actual_mass h (walls (by norm_num : (0:ℚ)<1) _ _ _)).mul
    (gaussianMass_valid _ _ (walls (by norm_num : (0:ℚ)<1) _ _ _))

end Wits.Gaussian.V13.Knots.Algo

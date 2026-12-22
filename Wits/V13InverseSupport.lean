/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseRectangle

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Inverse
open Central Refit Knots
variable {u v d w f₀ q r : ℝ} {f : ℝ → ℝ}

structure Cell (p : Parameters) (A B : ℝ → ℝ) (a b : ℝ) : Prop where
  h : Response p A B
  ab : a < b
  occ : Icc a b ⊆ closure (range B)
  inc : coord p A a < coord p A b

namespace Cell
variable (C : Cell p A B a b)
include C
theorem on_range (hv : v ∈ Icc a b) : coord p A v = state p B v :=
  (on_piece C.h (C.occ hv)).1

theorem bounds (hv : v ∈ Icc a b) : coord p A v ∈ domain p A a b := by
  have ha := C.on_range (left_mem_Icc.mpr C.ab.le)
  have hb := C.on_range (right_mem_Icc.mpr C.ab.le)
  rw [domain,ha,hb,C.on_range hv]
  exact ⟨C.h.state_mono hv.1,C.h.state_mono hv.2⟩

theorem inside (hv : v ∈ Icc a b) :
    band (coord p A v) (approx p A a b v) ⊆ domain p A a b := by
  have he := C.bounds hv
  have ht := secant_mem C.ab C.inc hv
  intro x hx
  exact ⟨(le_min he.1 ht.1).trans hx.1.le,hx.2.trans (max_le he.2 ht.2)⟩

theorem off (hx : x ∈ domain p A a b) (hv : v ∉ Icc a b) :
    flux p B (target p A a b) (x,v) = 0 := by
  have ha := C.on_range (left_mem_Icc.mpr C.ab.le)
  have hb := C.on_range (right_mem_Icc.mpr C.ab.le)
  have he := C.h.state_at x
  have hu := secant_mem C.inc C.ab hx
  change target p A a b x ∈ Icc a b at hu
  rw [domain,ha,hb] at hx
  simp only [flux,diffInd]
  by_cases h : B x ≤ v
  · have ht := C.h.state_mono h
    rw [if_pos h]
    split
    · ring
    have ha' : v < a := lt_of_not_ge fun ha' => hv ⟨ha',by linarith [hu.2]⟩
    have hv' := C.h.state_mono ha'.le
    rw [show state p B v = x by linarith [hx.1],sub_self,zero_mul]
  have ht := C.h.state_mono (le_of_not_ge h)
  rw [if_neg h]
  split
  swap
  · ring
  have hb' : b < v := lt_of_not_ge fun hb' => hv ⟨by linarith [hu.1],hb'⟩
  have hv' := C.h.state_mono hb'.le
  rw [show state p B v = x by linarith [hx.2],sub_self,zero_mul]
end Cell
end Inverse

end Wits.Gaussian.V13

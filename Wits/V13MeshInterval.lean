/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13MeshSegment

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}
open Knots Knots.Algo Oracle
variable {a : Plant} {q : ℕ} {x y u v l r M z : ℝ} {A B : ℝ → ℝ}

def pairCuts (l r : ℚ) : Finset ℚ := {l,r}
def pairSide (l r : ℚ) (z : ↥(pairCuts l r)) : Bool := decide (z.val = r)

theorem pair_region {l r : ℚ} (hl : l < r) :
    region (pairCuts l r) (pairSide l r) = Ioc (l:ℝ) (r:ℝ) := by
  ext x
  constructor
  · intro hx
    have he : address (pairCuts l r) x = pairSide l r := hx
    have h₁ := congrFun he (⟨l,by simp [pairCuts]⟩ : ↥(pairCuts l r))
    have h₂ := congrFun he (⟨r,by simp [pairCuts]⟩ : ↥(pairCuts l r))
    simp [address,pairSide,hl.ne] at h₁ h₂
    exact ⟨h₁,h₂⟩
  intro hx
  change address _ x = _
  funext z
  obtain ⟨v,hv⟩ := z
  simp [pairCuts] at hv
  rcases hv with rfl|rfl
  · simp [address,pairSide,hl.ne,not_le.mpr hx.1]
  simp [address,pairSide,hx.2]

def chord (l r u v : ℚ) : Formula := ((v-u)/(r-l),u-(v-u)/(r-l)*l)

theorem endpoints {l r : ℚ} (hl : l < r) (u v : ℚ) :
    line (chord l r u v) l = (u:ℝ) ∧ line (chord l r u v) r = (v:ℝ) := by
  have hh : (r:ℝ)-l ≠ 0 := sub_ne_zero.mpr (Rat.cast_lt.mpr hl).ne'
  simp only [line,chord]
  push_cast
  constructor <;> field_simp <;> ring
def segmentMeter (a : Plant) (q : ℕ) (l r u v : ℚ) : Raw :=
  if l < r then meter a q (pairCuts l r) (pairSide l r) (chord l r u v) else lit 0

theorem segmentMeter_ok (h : Matches a p) (q : ℕ) {l r : ℚ} (hl : l ≤ r) (u v : ℚ) :
    Valid (segmentMeter a q l r u v) (segment p ((output h).U q) l r u v) := by
  rcases hl.eq_or_lt with h₀|h₀
  · subst r
    simpa [segmentMeter,cost_zero] using Oracle.const_ok 0
  rw [segmentMeter,if_pos h₀]
  have hx := meter_ok h q (pairCuts l r) (pairSide l r) (chord l r u v)
  rw [pair_region h₀,segment_expense _ _ _ (Rat.cast_le.mpr h₀.le),
    (endpoints h₀ u v).1,(endpoints h₀ u v).2] at hx
  exact hx

end Wits.Gaussian.V13.Design.Mesh

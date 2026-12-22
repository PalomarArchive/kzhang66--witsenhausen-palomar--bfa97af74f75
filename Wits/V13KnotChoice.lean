/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotTilt

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Knots
open Central Refit Stage
variable {M r v m ρ : ℝ} {s : Set ℝ} {μ : Measure ℝ}

abbrev Formula := ℚ × ℚ
structure Decision where
  replacement : Formula
  low : ℚ
  high : ℚ
  proposedLow : ℚ
  proposedHigh : ℚ

def Decision.read (z : Decision) (d : Formula) :=
  if z.proposedHigh < z.high then d else z.replacement

def valid (p : Parameters) (A : ℝ → ℝ) (s : Set ℝ) (m r : ℝ) (d : Formula) (z : Decision) :=
  0 < z.replacement.1 ∧
  (z.low:ℝ) ≤ expense p A s z.replacement ∧ expense p A s z.replacement ≤ z.high ∧
  (z.high:ℝ)-z.low ≤ p.source.real s*r/4 ∧
  (z.proposedLow:ℝ) ≤ expense p A s d ∧ expense p A s d ≤ z.proposedHigh ∧
  (z.proposedHigh:ℝ)-z.proposedLow ≤ p.source.real s*r/4 ∧
  (z.high:ℝ) ≤ Hcell p A s m+p.source.real s*r/2 ∧
  (d.1 ≤ 0 → z.high ≤ z.proposedHigh)

theorem valid_exists (h : Response p A B) (hm : mean p s m) (hr : 0 < r) (d : Formula) :
    ∃ z, valid p A s m r d z := by
  rcases (measureReal_nonneg (μ := p.source) (s := s)).eq_or_lt with h0|h0
  · have hz : p.source s = 0 := ((ENNReal.toReal_eq_zero_iff _).mp h0.symm).resolve_right (measure_ne_top _ _)
    refine ⟨⟨(1,0),0,0,0,0⟩,?_⟩
    norm_num [valid,expense,(best_constant h hm).1,Measure.restrict_eq_zero.mpr hz,←h0]
  let t := p.source.real s*r/32
  have ht : 0 < t := by unfold t;positivity
  obtain ⟨d',hp,he⟩ := near_affine h hm (show 0 < r/32 by positivity) h0
  have hc : expense p A s d' < Hcell p A s m+t := he.trans_eq (by unfold t;ring)
  obtain ⟨l,h1,h2⟩ := exists_rat_btwn (show expense p A s d'-t < expense p A s d' by linarith)
  obtain ⟨u,h3,h4⟩ := exists_rat_btwn (show expense p A s d' < expense p A s d'+t by linarith)
  obtain ⟨l',h5,h6⟩ := exists_rat_btwn (show expense p A s d-t < expense p A s d by linarith)
  obtain ⟨u',h7,h8⟩ := exists_rat_btwn
    (show expense p A s d+2*t < expense p A s d+3*t by linarith)
  have ht' : p.source.real s*r = 32*t := by unfold t;ring
  refine ⟨⟨d',l,u,l',u'⟩,hp,h2.le,h3.le,?_,h6.le,?_,?_,?_,?_⟩
  · dsimp;linarith
  · dsimp;linarith
  · dsimp;linarith
  · dsimp;linarith
  intro hd
  change u ≤ u'
  apply Rat.cast_le (K := ℝ) |>.mp
  linarith only [hc,h4,h7,nonpositive_line h hm d hd]

theorem decision_sound {d : Formula} {z : Decision} (hv : valid p A s m r d z) (hr : 0 < r) :
    0 < (z.read d).1 ∧
    expense p A s (z.read d) ≤ Hcell p A s m+p.source.real s*r ∧
    expense p A s (z.read d) ≤ expense p A s d+p.source.real s*r/4 ∧
    (z.proposedHigh < z.low → z.read d = d) := by
  obtain ⟨hp,hl,ht,_,h₁,h₂,h₃,h₄,h₅⟩ := hv
  have hh := mul_nonneg (measureReal_nonneg (μ := p.source) (s := s)) hr.le
  have hu : (z.low : ℝ) ≤ z.high := hl.trans ht
  unfold Decision.read
  split
  · rename_i he
    have hi := Rat.cast_lt (K := ℝ) |>.mpr he
    exact ⟨lt_of_not_ge fun hn => (not_lt.mpr (h₅ hn)) he,by linarith,by linarith,fun _ => rfl⟩
  rename_i he
  have hi := Rat.cast_le (K := ℝ) |>.mpr (le_of_not_gt he)
  refine ⟨hp,by linarith,by linarith,?_⟩
  intro hn
  exact (he (hn.trans_le ((Rat.cast_le (K := ℝ)).mp hu))).elim
end Knots

end Wits.Gaussian.V13

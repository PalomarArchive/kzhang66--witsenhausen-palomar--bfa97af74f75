/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoBounds

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

def Band.square (u : Band) :=
  Band.mk ((max 0 (max u.lo (-u.hi)))^2) ((max u.hi (-u.lo))^2)

def Band.times (u v : Band) := Band.mk (u.lo*v.lo) (u.hi*v.hi)

variable {L H : ℕ → Band} {x y : ℝ}

theorem Tracks.square (h : Tracks L x) :
    Tracks (fun i => (L i).square) (x^2) := by
  constructor
  · intro i
    simp only [Band.square,Rat.cast_pow,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
    have he := max_le (abs_nonneg x) (max_le ((h.left i).trans (le_abs_self _))
      ((neg_le_neg (h.right i)).trans (neg_le_abs _)))
    simpa only [sq_abs] using pow_le_pow_left₀ (le_max_left _ _) he 2
  · intro i
    simp only [Band.square,Rat.cast_pow,Rat.cast_max,Rat.cast_neg]
    have he : |x| ≤ max ((L i).hi:ℝ) (-((L i).lo:ℝ)) := by
      rw [abs_eq_max_neg]
      exact max_le_max (h.right i) (neg_le_neg (h.left i))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  · have ht := ((tendsto_const_nhds (x := (0:ℝ))).max (h.low.max h.high.neg)).pow 2
    simpa [Band.square,←abs_eq_max_neg,max_eq_right (abs_nonneg x)] using ht
  · simpa [Band.square,←abs_eq_max_neg] using (h.high.max h.low.neg).pow 2

theorem Tracks.sq_times (h : Tracks L x) (g : Tracks H y) :
    Tracks (fun i => (L i).square.times (H i).square) (x^2*y^2) := by
  constructor
  · intro i
    simp only [Band.times,Rat.cast_mul]
    exact mul_le_mul (h.square.left i) (g.square.left i)
      (by dsimp [Band.square];positivity) (sq_nonneg _)
  · intro i
    simp only [Band.times,Rat.cast_mul]
    exact mul_le_mul (h.square.right i) (g.square.right i)
      (sq_nonneg _) ((sq_nonneg _).trans (h.square.right i))
  · simpa [Band.times] using h.square.low.mul g.square.low
  · simpa [Band.times] using h.square.high.mul g.square.high

end Wits.Gaussian.V13.Knots.Algo

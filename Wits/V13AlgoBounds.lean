/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoPost

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

structure Band where
  lo : ℚ
  hi : ℚ

structure Tracks (L : ℕ → Band) (x : ℝ) : Prop where
  left : ∀ n, ((L n).lo : ℝ) ≤ x
  right : ∀ n, x ≤ ((L n).hi : ℝ)
  low : Tendsto (fun n => ((L n).lo:ℝ)) atTop (𝓝 x)
  high : Tendsto (fun n => ((L n).hi:ℝ)) atTop (𝓝 x)

def step (n : ℕ) : ℚ := 1/((n:ℚ)+1)

theorem step_pos (n : ℕ) : 0 < step n := by unfold step;positivity

theorem step_zero : Tendsto (fun n : ℕ => (step n:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    by
      apply tendsto_atTop.2
      intro z
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z)] with i hi
      exact le_trans hi (le_add_of_nonneg_right zero_le_one)
  simpa [step] using h.const_div_atTop 1

def Band.fixed (q : ℚ) := Band.mk q q

def Band.add (u v : Band) := Band.mk (u.lo + v.lo) (u.hi + v.hi)

def Band.diff (u v : Band) := Band.mk (u.lo - v.hi) (u.hi - v.lo)

def Band.scale (q : ℚ) (u : Band) :=
  if 0 ≤ q then Band.mk (q*u.lo) (q*u.hi) else Band.mk (q*u.hi) (q*u.lo)

variable {L H : ℕ → Band} {x y : ℝ}

theorem fixed_ok (q : ℚ) : Tracks (fun _ => Band.fixed q) (q:ℝ) :=
  ⟨fun _ => le_rfl,fun _ => le_rfl,tendsto_const_nhds,tendsto_const_nhds⟩

theorem Tracks.add (h : Tracks L x) (g : Tracks H y) :
    Tracks (fun i => (L i).add (H i)) (x+y) := by
  constructor
  · intro i; simpa [Band.add] using add_le_add (h.left i) (g.left i)
  · intro i; simpa [Band.add] using add_le_add (h.right i) (g.right i)
  · simpa [Band.add] using h.low.add g.low
  · simpa [Band.add] using h.high.add g.high

theorem Tracks.diff (h : Tracks L x) (g : Tracks H y) :
    Tracks (fun i => (L i).diff (H i)) (x-y) := by
  constructor
  · intro i; simpa [Band.diff] using sub_le_sub (h.left i) (g.right i)
  · intro i; simpa [Band.diff] using sub_le_sub (h.right i) (g.left i)
  · simpa [Band.diff] using h.low.sub g.high
  · simpa [Band.diff] using h.high.sub g.low

theorem Tracks.scale (h : Tracks L x) (d : ℚ) :
    Tracks (fun i => Band.scale d (L i)) ((d:ℝ)*x) := by
  by_cases hd : 0 ≤ d
  · have hp : (0:ℝ) ≤ d := by exact_mod_cast hd
    constructor
    · intro i; simpa [Band.scale,hd] using mul_le_mul_of_nonneg_left (h.left i) hp
    · intro i; simpa [Band.scale,hd] using mul_le_mul_of_nonneg_left (h.right i) hp
    · simpa [Band.scale,hd] using h.low.const_mul (d:ℝ)
    · simpa [Band.scale,hd] using h.high.const_mul (d:ℝ)
  have hp : (d:ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hd
  constructor
  · intro i; simpa [Band.scale,hd] using mul_le_mul_of_nonpos_left (h.right i) hp
  · intro i; simpa [Band.scale,hd] using mul_le_mul_of_nonpos_left (h.left i) hp
  · simpa [Band.scale,hd] using h.high.const_mul (d:ℝ)
  · simpa [Band.scale,hd] using h.low.const_mul (d:ℝ)

end Wits.Gaussian.V13.Knots.Algo

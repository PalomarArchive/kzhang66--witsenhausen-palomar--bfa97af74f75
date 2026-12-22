/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoOracleBand
public import Wits.V13AlgoSquare
public import Wits.V13AlgoCells

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

def affineBand (d : Formula) (I : Band) := (Band.scale d.1 I).add (Band.fixed d.2)

def pairPrice (a : Plant) (q : ℕ) (d : Formula) (n : ℕ) (X Z : Band) : Band :=
  let S := affineBand d X
  let H := observation a q n (S.add Z)
  ((readBand a.k n).square.times (S.diff X).square).add (S.diff H).square

noncomputable def actualPair (p : Parameters) (A : ℝ → ℝ) (d : Formula) (x z : ℝ) :=
  p.k^2*(line d x-x)^2 + (line d x-p.fit A (line d x+z))^2

theorem tracks_line (d : Formula) (x : ℝ) :
    Tracks (fun n => affineBand d (cellBox x n)) (line d x) :=
  ((box_tracks x).scale d.1).add (fixed_ok d.2)

theorem pair_tracks (h : Matches a p) (q : ℕ) (d : Formula) (x z : ℝ) :
    Tracks (fun n => pairPrice a q d n (cellBox x n) (cellBox z n))
      (actualPair p ((output h).U q) d x z) := by
  have hs := tracks_line d x
  have hg := tracks_post h q (hs.add (box_tracks z))
  exact ((tracks_raw h.k).sq_times (hs.diff (box_tracks x))).add (hs.diff hg).square

def stageLimit (a : Plant) : ℚ := 2*Oracle.size a.s + 1 / base a.k a.hk

theorem stageLimit_pos (a : Plant) : 0 < stageLimit a := by
  have hs := Oracle.size_pos a.s
  have hk := base_pos a.k a.hk
  unfold stageLimit
  positivity

theorem fit_size (h : Matches a p) (q : ℕ) (y : ℝ) :
    |p.fit ((output h).U q) y| ≤ 2*|y|+(stageLimit a:ℝ) := by
  have ha := (output h).along.adm q
  letI := (Measure.isProbabilityMeasure_map_iff (μ := p.source) ha.sig.aemeasurable).mpr inferInstance
  have hg := post_growth (signal_moment p.source_moment.1 ha).2.1 y
  rw [integral_map ha.sig.aemeasurable
    (show Measurable (fun v : ℝ => v^2) by fun_prop).aestronglyMeasurable] at hg
  refine hg.trans (add_le_add le_rfl ((Knots.moment (output h) q).trans ?_))
  unfold stageLimit Knots.size
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self p.σ).trans h.s.bound) (by norm_num))
    (one_div_le_one_div_of_le (by exact_mod_cast base_pos a.k a.hk) (h.k.floor _))

end Wits.Gaussian.V13.Knots.Algo

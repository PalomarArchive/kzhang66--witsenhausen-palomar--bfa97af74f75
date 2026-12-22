/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoSumCells
public import Wits.V13AlgoOracleBand

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

open Quad Grid Cutoff

abbrev Table := ℕ → Bin → Band
def floorSample (H : Table) : Samples := fun n i => max 0 (H n i).lo
def lowTable (a : Plant) (H : Table) (n : ℕ) := readLow (estimate a (floorSample H) n) n

variable {g : ℝ × ℝ → ℝ} {H : Table}

theorem floor_bounds {t : ℝ × ℝ} (hg : 0 ≤ g t)
    (ht : Tracks (fun n => H n (index n t)) (g t)) (n : ℕ) :
    0 ≤ paint (floorSample H) n t ∧ paint (floorSample H) n t ≤ g t := by
  rw [paint_eq]
  split
  · unfold floorSample
    push_cast
    exact ⟨le_max_left _ _,max_le hg (ht.left n)⟩
  exact ⟨le_rfl,hg⟩

theorem floor_point {t : ℝ × ℝ} (hg : 0 ≤ g t)
    (ht : Tracks (fun n => H n (index n t)) (g t)) :
    Tendsto (fun n => paint (floorSample H) n t) atTop (𝓝 (g t)) := by
  have he := (tendsto_const_nhds (x := (0:ℝ))).max ht.low
  rw [max_eq_right hg] at he
  apply he.congr'
  filter_upwards [in_tiles t] with n hn
  simp [paint_eq,floorSample,hn]

theorem table_limit (h : Matches a p) (hi : Integrable g (p.source.prod noise))
    (hg : ∀ t, 0 ≤ g t)
    (ht : ∀ᵐ t ∂p.source.prod noise, Tracks (fun n => H n (index n t)) (g t)) :
    (∀ n, (lowTable a H n:ℝ) ≤ ∫ t, g t ∂p.source.prod noise) ∧
    Tendsto (fun n => (lowTable a H n:ℝ)) atTop (𝓝 (∫ t, g t ∂p.source.prod noise)) := by
  have he := estimate_ok h (floorSample H)
  constructor
  · intro n
    refine (readLow_le (he n) n).1.trans (integral_mono_ae (paint_integrable _ _ _) hi ?_)
    filter_upwards [ht] with t htt
    exact (floor_bounds (g := g) (hg t) htt n).2
  apply low_tends (F := estimate a (floorSample H)) he
  refine tendsto_integral_of_dominated_convergence g
    (fun n => (paint_integrable p (floorSample H) n).aestronglyMeasurable) hi ?_ ?_
  · intro n
    filter_upwards [ht] with t htt
    have hh := floor_bounds (g := g) (hg t) htt n
    rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
    exact hh.2
  filter_upwards [ht] with t htt
  exact floor_point (g := g) (hg t) htt

end Wits.Gaussian.V13.Knots.Algo

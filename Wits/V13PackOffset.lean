/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackShift
public import Wits.WideAverage

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

theorem offset_eq (p : Parameters) (hd : 0 < d) (t : ℝ) :
    (∫ x, (lattice d t x-x)^2 ∂p.source) = heat (grid d) (d^2/4) p.σ (d*(t-1/2)) := by
  have hm : Measurable (fun z : ℝ => p.σ*z) := measurable_const.mul measurable_id
  have hj : Measurable (fun x => (lattice d t x-x)^2) :=
    ((grid_fixed d t).sub measurable_id).pow_const (2:ℕ)
  rw [← rescaled p,integral_map hm.aemeasurable hj.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  rw [whole_cell hd,residual hd,residual hd]
  rw [show (d*(t-1/2)+p.σ*z)/d+1/2 = p.σ*z/d+t by field_simp;ring]

theorem centered_best (p : Parameters) (hd : 0 < d) (t : ℝ) :
    M p d ≤ ∫ x, (lattice d t x-x)^2 ∂p.source := by
  rw [offset_eq p hd,← cost_as_cap p hd,← heat_as_cost]
  exact best hd (by positivity) _ _

theorem M_le (p : Parameters) (hd : 0 < d) : M p d ≤ d^2/12 := by
  obtain ⟨t,_,ht⟩ := choose_offset p.source hd
  exact (centered_best p hd t).trans ht
end Wits.Gaussian.V13.Fin.Pack

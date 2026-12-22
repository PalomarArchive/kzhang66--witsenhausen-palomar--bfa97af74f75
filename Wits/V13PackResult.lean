/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackLimit

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

theorem heat_as_cost (p : Parameters) (c : ℝ) (P : Set ℝ) :
    heat P c p.σ 0 = ∫ x, W P c x ∂p.source := by
  have hm : Measurable (fun z : ℝ => p.σ*z) := measurable_const.mul measurable_id
  rw [← rescaled p,integral_map hm.aemeasurable (W_cont _ _).aestronglyMeasurable]
  simp [heat]

theorem packing (p : Parameters) (hd : 0 < d) (hc : 0 ≤ c) : Packing p d c := by
  intro S hS
  have hx : ∀ v ∈ S, infDist 0 (grid d) ≤ |(0:ℝ)-v| := by
    intro v _
    rw [infDist_zero_of_mem (grid_zero _)]
    exact abs_nonneg _
  rw [← heat_as_cost,← heat_as_cost]
  exact dominate hd hS hc p.σ hx

variable {T : ℝ → ℝ} {ℓ A : ℝ}

theorem C7 (ha : Admissible p.source T (p.fit T))
    (ho : p.cost T (p.fit T) = p.optimum) (hl : 0 < ℓ) (hd : 2*ℓ < d)
    (hA : 0 < A) (hs : 2*p.k^2*A < ℓ^2*TableBound.Q (d/2)) (hw : 0 < w)
    (hc : c = min (A/2) (d^2/4)) :
    (∫ x, W (grid d) c x ∂p.source)/C (p.k^2) ℓ + B p T/(2*p.k^2) ≤ p.optimum/p.k^2 ∧
    p.optimum/p.k^2 ≤ min (p.σ^2) (M p w + 8*((w/2)*bell (w/2)+TableBound.Q (w/2))/p.k^2) :=
  finite_comparison ha ho hl hd hA hs hw hc (packing p (by linarith) (by rw [hc];positivity))

theorem eq_4_2 (p : Parameters) (hD : 16 ≤ Real.log (1/p.k)) :
    let D := Real.log (1/p.k)
    let r := p.optimum/(p.k^2*M p (4*√D))
    1-4*(Real.log D/D) ≤ r ∧ r ≤ 1+2*(Real.log D/D) :=
  eq_4_2_given_packing p hD (fun d hd => packing p (by linarith) (by positivity))
end Wits.Gaussian.V13.Fin.Pack

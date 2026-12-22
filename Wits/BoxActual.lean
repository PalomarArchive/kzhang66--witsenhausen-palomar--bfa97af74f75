/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxPrice
public import Wits.GridPolicy

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 2200000
open Finset
set_option maxRecDepth 5000

def send (p : Parameters) (a : ℤ) (t : Steps) (x : ℝ) := table a t (x/p.σ)

theorem table_pair (p : Parameters) (a : ℤ) (t : Steps) (d : ℤ) (u : Steps) :
    Admissible p.source (send p a t) (table d u) := by
  obtain ⟨M,hM,h1⟩ := table_bdd a t
  obtain ⟨N,hN,h2⟩ := table_bdd d u
  refine p.growth_admissible ((table_meas a t).comp (measurable_id.div_const _))
    (table_meas d u) (add_nonneg hM hN) (fun x => ?_) (fun y => ?_)
  · exact (h1 _).trans (by linarith [abs_nonneg x])
  exact (h2 _).trans (by linarith [abs_nonneg y])

theorem rescaled (p : Parameters) : noise.map (fun z => p.σ*z) = p.source := by
  rw [noise,gaussianReal_map_const_mul]
  simp [Parameters.source]
  rfl

def charge (p : Parameters) (d : ℤ) (u : Steps) (i : ℤ) (z : ℝ) :=
  row (p.k^2) (R (table d u)) (p.σ*z) (val i)

theorem charge_formula (p : Parameters) (a : ℤ) (t : Steps) (d : ℤ) (u : Steps) :
    Integrable (fun z => charge p d u (pick a t z) z) noise ∧
    p.cost (send p a t) (table d u) = ∫ z, charge p d u (pick a t z) z ∂noise := by
  have ht := table_pair p a t d u
  have hi := row_int ht (p.k^2)
  have hm : Measurable (fun z : ℝ => p.σ*z) := measurable_const.mul measurable_id
  rw [Parameters.cost,J_row ht,←rescaled p]
  rw [←rescaled p] at hi
  have hi' := hi.comp_measurable hm
  rw [integral_map hm.aemeasurable hi.aestronglyMeasurable]
  simp only [Function.comp_def,send,mul_div_cancel_left₀ _ p.hs.ne'] at hi' ⊢
  exact ⟨hi',rfl⟩

theorem quad_int (s : ℝ) (r : ℤ → ℤ) (a : ℤ) (t : Steps) (ho : ordered t) :
    Integrable (fun z => quad s r (pick a t z) z) noise := by
  have h := (expect_table (quad s r) (fun i => (unit_quadratic _ _ _ _).1) 0 a t ho).1
  simpa only [zero_add] using h

theorem multiplier_pos : 0 < (multiplier:ℝ) := by
  unfold multiplier B P
  have := unit_pos
  have := prec_pos
  positivity

end Wits.Gaussian.TableBound

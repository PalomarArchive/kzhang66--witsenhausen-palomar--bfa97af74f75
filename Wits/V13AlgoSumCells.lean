/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoGrid

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

open Quad Grid Cutoff

abbrev Samples := ℕ → Bin → ℚ
def estimate (a : Plant) (F : Samples) (n : ℕ) : Raw :=
  rawSum (tiles n) (fun i => prod (tileMass a n i) (lit (F n i)))

noncomputable def paint (F : Samples) (n : ℕ) (t : ℝ × ℝ) :=
  ∑ i ∈ tiles n, (slab n i).indicator (fun _ => (F n i:ℝ)) t

theorem paint_eq (F : Samples) (n : ℕ) (t : ℝ × ℝ) :
    paint F n t = if index n t ∈ tiles n then (F n (index n t):ℝ) else 0 := by
  unfold paint
  by_cases h : index n t ∈ tiles n
  · rw [if_pos h,Finset.sum_eq_single_of_mem (index n t) h]
    · rw [indicator_of_mem ((slab_iff _ _ _).mpr rfl)]
    exact fun i _ hi => indicator_of_notMem (fun ht => hi ((slab_iff _ _ _).mp ht).symm) _
  rw [if_neg h]
  exact Finset.sum_eq_zero fun i hi =>
    indicator_of_notMem (fun ht => h (((slab_iff _ _ _).mp ht).symm ▸ hi)) _

theorem in_tiles (t : ℝ × ℝ) : ∀ᶠ n in atTop, index n t ∈ tiles n := by
  filter_upwards [cells_eventually t.1,cells_eventually t.2] with n hx hz
  exact Finset.mem_product.mpr ⟨hx,hz⟩

theorem paint_integrable (p : Parameters) (F : Samples) (n : ℕ) :
    Integrable (paint F n) (p.source.prod noise) :=
  integrable_finsetSum _ fun i _ => (integrable_const _).indicator (slab_meas n i)

theorem estimate_ok (h : Matches a p) (F : Samples) (n : ℕ) :
    Valid (estimate a F n) (∫ t, paint F n t ∂p.source.prod noise) := by
  have hi (i : Bin) (_ : i ∈ tiles n) :
      Integrable ((slab n i).indicator (fun _ => (F n i:ℝ))) (p.source.prod noise) :=
    (integrable_const _).indicator (slab_meas n i)
  unfold paint
  rw [integral_finsetSum _ hi]
  refine sum_valid fun i _ => ?_
  rw [integral_indicator_const _ (slab_meas n i),smul_eq_mul]
  exact (tileMass_valid h n i).mul (Oracle.const_ok _)

end Wits.Gaussian.V13.Knots.Algo

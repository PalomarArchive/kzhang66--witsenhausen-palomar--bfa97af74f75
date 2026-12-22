/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14PinSlope

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Spline Central
open Function
variable {p : Parameters} {a b l t v x y q ε c : ℝ} {S T P : ℝ → ℝ}
variable {n i j m : ℕ} {M : Mesh a b n} {H : Branch p a b}

theorem pin_rising {L : ℕ → ℕ} {G : ∀ n, Mesh a b (L n)} {U : ℕ → ℝ → ℝ}
    (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (G n))
    (hp : ∀ n, H.pinned {a,b} (G n) (U n)) :
    ∀ᶠ n in atTop, rising (G n) (U n) := by
  obtain ⟨c,hc,hd⟩ := node_floor H
  obtain ⟨B,hB,hb⟩ := Branch.pin_uniform Subset.rfl hl hg hp
  have hh : Tendsto (fun n => (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hl
  filter_upwards [hb,hh.eventually (eventually_gt_atTop (2*B/c))] with n hn hx
  intro i hi
  have hu : 0 < (L n:ℝ) := Nat.cast_pos.mpr (G n).hn
  have hz : 2*(B/(L n:ℝ)^2) < c/(L n:ℝ) := by
    have hm := (div_lt_iff₀ hc).mp hx
    rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) hu]
    exact (mul_lt_mul_of_pos_right hm hu).trans_eq (by ring)
  linarith only [hz,hd (hg n) i hi,(abs_le.mp (hn _ ((G n).node hi.le))).2,
    (abs_le.mp (hn _ ((G n).node hi))).1]

theorem fixed_branch (H : Branch p a b) (hq : (∫ x in Icc a b, H.coeff x) < q) :
    ∀ᶠ n : ℕ in atTop, ∃ S C, Panel a b (H.T a) (H.T b) S C ∧ C.card+1 ≤ n ∧
      (n:ℝ)^4*(∫ x in Ioc a b, panelLoss p H.T H.T S x) < q := by
  let L : ℕ → ℕ := fun n => max n 1
  have hl : Tendsto L atTop atTop := tendsto_atTop_mono (fun n => le_max_left n 1) tendsto_id
  choose G hg using fun n => H.mesh_exists (n := L n) (le_max_right _ 1)
  choose U hu using fun n => (H.pinned_unique (E := {a,b}) Subset.rfl (G n)).exists
  have h1 := Branch.pin_old_limit Subset.rfl hl hg hu
  filter_upwards [eventually_ge_atTop 1,pin_rising hl hg hu,h1.eventually_lt_const hq]
    with n hn hr hx
  obtain ⟨hp,he⟩ := pin_panel (hu n) hr
  have heq : L n = n := max_eq_left hn
  refine ⟨_,_,hp,(mesh_count (G n)).trans_eq heq,?_⟩
  rw [he]
  rwa [heq] at hx

end Wits.Gaussian.V14

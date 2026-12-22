/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotStieltjes
public import Wits.V13KnotPrice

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

def tag (B : ℝ → ℝ) (v x : ℝ) := if B x ≤ v then (0:ℝ) else 1

theorem tag_eq (h : Response p A B) (v x : ℝ) :
    (x-state p B v)*tag B v x = max (x-state p B v) 0 := by
  unfold tag
  by_cases hh : B x ≤ v
  · have he := (h.state_at x).symm.le.trans (h.state_mono hh)
    rw [if_pos hh,mul_zero,max_eq_right (sub_nonpos.mpr he)]
  have he := (h.state_mono (le_of_not_ge hh)).trans_eq (h.state_at x)
  rw [if_neg hh,mul_one,max_eq_left (sub_nonneg.mpr he)]

theorem price_formula (h : Response p A B) (hm : mean p s m) (v : ℝ) :
    (∫ x in s, flux p B (fun _ => B m) (x,v) ∂p.source) = price p s m (state p B v) := by
  let r := state p B v
  have hh : (fun x => flux p B (fun _ => B m) (x,v)) =
      fun x => max (x-r) 0-(x-r)*tag B v m := by
    funext x
    unfold r
    rw [← tag_eq h v x]
    simp only [flux,diffInd,tag]
    split_ifs <;> ring
  have ht : IntegrableOn (fun x => x-r) s p.source :=
    ((id_int p).sub (integrable_const r)).integrableOn
  rw [hh,integral_sub (right_int p r).integrableOn (ht.mul_const _),integral_mul_const,
    mean_sub hm,mul_assoc,price,←tag_eq h v m]

theorem const_ok (p : Parameters) (c : ℝ) : Signal p (fun _ => c) :=
  ⟨measurable_const,integrable_const _⟩

theorem price_fubini (h : Response p A B) (hm : mean p s m) :
    Integrable (price p s m) (db p B) ∧
    (∫ x in s, ∫ v, flux p B (fun _ => B m) (x,v) ∂volume ∂p.source) =
       ∫ r, price p s m r ∂db p B := by
  have hi : Integrable (flux p B (fun _ => B m)) ((p.source.restrict s).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (h.flux_int (const_ok p (B m))).restrict
  have hh := hi.integral_prod_right
  have he := (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  simp_rw [price_formula h hm] at hh he
  have hp := (price_cont p s m).measurable
  rw [db,integrable_map_measure hp.aestronglyMeasurable h.state_cont.measurable.aemeasurable,
    integral_map h.state_cont.measurable.aemeasurable hp.aestronglyMeasurable]
  exact ⟨hh,he⟩

def bill (p : Parameters) (A : ℝ → ℝ) (x t : ℝ) := row (p.k^2) (R (p.fit A)) x t

theorem cell_exact (h : Response p A B) (hm : mean p s m) :
    (∫ x in s, bill p A x (B m) ∂p.source)-(∫ x in s, bill p A x (B x) ∂p.source) =
       2*p.k^2*(∫ r, price p s m r ∂db p B) := by
  have hi := row_int (fitted_cross (const_ok p (B m)) h.input) (p.k^2)
  have hj := row_int (fitted_cross h.output h.input) (p.k^2)
  rw [← (price_fubini h hm).2,← integral_const_mul]
  unfold bill
  rw [← integral_sub hi.integrableOn hj.integrableOn]
  apply integral_congr_ae
  filter_upwards with x
  have he := h.point_loss (fun _ => B m) x
  rw [defect,h.contact_at m,sub_self,zero_add] at he
  exact he
end Knots

end Wits.Gaussian.V13

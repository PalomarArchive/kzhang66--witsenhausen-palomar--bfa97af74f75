/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14WindowBound

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search V13.Design
variable {p : Parameters} {T S H : ℝ → ℝ} {K : Set ℝ}
variable {a b t w ε δ : ℝ} {C : Finset ℝ}
variable {α x : ℝ} {I : Set ℝ}
open V13.Design.Mesh
variable {U Hs : ℕ → ℝ → ℝ} {D : ℕ → Finset ℝ} {F : ℝ → ℝ}
variable {M : ℕ → ℕ} {B z : ℝ}
open scoped Classical
variable {J : Set ℝ} {c d q : ℝ}

theorem PieceSequence.window_intervals (s : PieceSequence p T U Hs D) (hab : a < b)
    (hI : MeasurableSet I) (hsub : K ⊆ interior I)
    (hK : IsCompact K) (hk : K ⊆ curved T) (ha : α ∈ Ioo (0:ℝ) 1) :
    windowBound p U D I (weightedPart p T K α) a b := by
  have hi := wpart_int p hK hk α
  refine glue_intervals (P := windowBound p U D I (weightedPart p T K α)) hab
    (fun _ _ _ hl hr => s.join_window hI hi hl hr) ?_
  intro x _
  by_cases hx : x ∈ K
  · refine ⟨I,mem_interior_iff_mem_nhds.mp (hsub hx),?_⟩
    exact fun _ _ hlr hs => window_of_subset hs (s.on_intervals hlr hK hk ha)
  · refine ⟨Kᶜ,hK.isClosed.isOpen_compl.mem_nhds hx,?_⟩
    intro l r _ hs
    exact s.empty_window (fun _ hy => wpart_off p T α (hs (Ioc_subset_Icc_self hy)))

theorem PieceSequence.region_bound (s : PieceSequence p T U Hs D)
    (hI : MeasurableSet I) (hsubI : K ⊆ interior I)
    (hK : IsCompact K) (hk : K ⊆ curved T) (ha : α ∈ Ioo (0:ℝ) 1) :
    ∃ N : ℕ, ∀ᶠ n in atTop, ∀ w : ℝ, 0 ≤ w →
      tangent w (α * ∫ x in K, Mesh.weight p T x) (((inRegion (D n) I).card:ℝ) + N) ≤
        720 * ∫ x in I, lost p (U n) x := by
  obtain ⟨a,ha'⟩ := hK.bddBelow
  obtain ⟨b,hb⟩ := hK.bddAbove
  let l := min a b - 1
  have hl : l < b := (sub_lt_self _ zero_lt_one).trans_le (min_le_right a b)
  have hsub : K ⊆ Ioc l b := fun x hx =>
    ⟨(sub_lt_self _ zero_lt_one).trans_le ((min_le_left a b).trans (ha' hx)),hb hx⟩
  have hmass : (∫ x in Ioc l b, weightedPart p T K α x) =
      α * ∫ x in K, Mesh.weight p T x := by
    unfold weightedPart
    rw [integral_indicator hK.measurableSet,Measure.restrict_restrict hK.measurableSet,
      inter_eq_self_of_subset_left hsub,integral_const_mul]
  obtain ⟨N,hN⟩ := s.window_intervals hl hI hsubI hK hk ha
  refine ⟨N,?_⟩
  filter_upwards [hN] with n hn
  intro w hw
  have hi := (s.gap n).1.indicator hI
  have hf (x) : 0 ≤ I.indicator (lost p (U n)) x :=
    indicator_nonneg (fun y _ => (s.gap n).2.1 y) x
  rw [← integral_indicator hI]
  rw [← hmass]
  refine le_trans ?_ ((hn w hw).trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (.of_forall hf)) (by norm_num)))
  have hc : ((inside (inRegion (D n) I) l b).card:ℝ) ≤ (inRegion (D n) I).card := by
    unfold inside;exact_mod_cast Finset.card_filter_le _ _
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add_left hc _)
    (by positivity : 0 ≤ 4*w^5)) _


end Wits.Gaussian.V14

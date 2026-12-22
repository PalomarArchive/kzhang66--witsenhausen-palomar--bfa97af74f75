/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14IntervalRate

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

def weightedPart (p : Parameters) (T : ℝ → ℝ) (K : Set ℝ) (α : ℝ) :=
  K.indicator (fun x => α * Mesh.weight p T x)

theorem weight_compact (p : Parameters) (hK : IsCompact K) (hk : K ⊆ curved T) :
    IntegrableOn (Mesh.weight p T) K := by
  exact ContinuousOn.integrableOn_compact hK (fun _ hx =>
    (weight_cont p (hk hx).1).continuousWithinAt)

theorem wpart_int (p : Parameters) (hK : IsCompact K) (hk : K ⊆ curved T) (α : ℝ) :
    Integrable (weightedPart p T K α) :=
  IntegrableOn.integrable_indicator (Integrable.const_mul (weight_compact p hK hk) α) hK.measurableSet

theorem wpart_limit {L : ℝ} (ha : α ∈ Ioo (0:ℝ) 1) (hk : K ⊆ curved T)
    (hL : 0 < L) (hh : Mesh.weight p T x ≤ L) :
    0 ≤ weightedPart p T K α x ∧ weightedPart p T K α x ≤ α*L := by
  unfold weightedPart
  by_cases h' : x ∈ K
  · rw [indicator_of_mem h']
    exact ⟨mul_nonneg ha.1.le (weight_regular p (hk h').1).1, mul_le_mul_of_nonneg_left hh ha.1.le⟩
  · rw [indicator_of_notMem h']
    exact ⟨le_rfl,(mul_pos ha.1 hL).le⟩

theorem wpart_off (p : Parameters) (T : ℝ → ℝ) (α : ℝ) (hy : x ∈ Kᶜ) :
    weightedPart p T K α x = 0 :=
  indicator_of_notMem (show x ∉ K from hy) _

theorem PieceSequence.on_intervals (s : PieceSequence p T U Hs D) (hab : a < b)
    (hK : IsCompact K) (hk : K ⊆ curved T) (ha : α ∈ Ioo (0:ℝ) 1) :
    pieceBound p U D (weightedPart p T K α) a b := by
  have hi := wpart_int p hK hk α
  refine glue_intervals (P := pieceBound p U D (weightedPart p T K α)) hab (fun _ _ _ hl hr => s.join hi hl hr) ?_
  intro x _
  by_cases hx : x ∈ K
  · obtain ⟨V,hV,hv,L,hL,hl,hh⟩ := small_profile p (hk hx) ha
    refine ⟨V,hV,?_⟩
    intro l r hlr hs
    obtain ⟨hc,hd⟩ := hh _ (nonempty_Icc.mpr hlr.le) hs
    have he : (1-α) ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ha.2,sub_lt_self _ ha.1⟩
    exact s.regular hlr (hs.trans hv) hc he hi
      (fun _ hy => wpart_limit ha hk hL (hl _ (hs (Ioc_subset_Icc_self hy)))) hd
  · refine ⟨Kᶜ,hK.isClosed.isOpen_compl.mem_nhds hx,?_⟩
    intro l r _ hs
    exact s.empty (fun _ hy => wpart_off p T α (hs (Ioc_subset_Icc_self hy)))

theorem PieceSequence.compact_bound (s : PieceSequence p T U Hs D)
    (hK : IsCompact K) (hk : K ⊆ curved T) (ha : α ∈ Ioo (0:ℝ) 1) :
    ∃ N : ℕ, ∀ᶠ n in atTop, ∀ w : ℝ, 0 ≤ w →
      tangent w (α * ∫ x in K, Mesh.weight p T x) (((D n).card:ℝ) + N) ≤
        720 * (p.cost (U n) (Hs n) - p.optimum) := by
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
  obtain ⟨N,hN⟩ := s.on_intervals hl hK hk ha
  refine ⟨N,?_⟩
  filter_upwards [hN] with n hn
  intro w hw
  obtain ⟨hi,hf,hu⟩ := s.gap n
  rw [← hmass]
  refine le_trans ?_ ((hn w hw).trans (mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral hi (.of_forall hf)).trans hu) (by norm_num)))
  have hc : ((inside (D n) l b).card:ℝ) ≤ (D n).card := by
    unfold inside;exact_mod_cast Finset.card_filter_le _ _
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add_left hc _)
    (by positivity : 0 ≤ 4*w^5)) _

end Wits.Gaussian.V14

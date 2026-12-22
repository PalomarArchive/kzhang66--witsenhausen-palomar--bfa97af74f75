/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14IntervalBoundary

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

def inRegion (C : Finset ℝ) (I : Set ℝ) := C.filter (· ∈ I)

theorem region_count (C : Finset ℝ) (I : Set ℝ) :
    (inRegion C I).card + (inRegion C Iᶜ).card = C.card := by
  have h := Finset.card_filter_add_card_filter_not (s := C) (· ∈ I)
  refine Eq.trans (congrArg (fun n => (inRegion C I).card + n) (congrArg Finset.card ?_)) h
  ext x
  simp only [inRegion,Finset.mem_filter,mem_compl_iff]

theorem region_inside (C : Finset ℝ) (h : Icc a b ⊆ I) :
    inside (inRegion C I) a b = inside C a b := by
  ext x
  simp only [inside,inRegion,Finset.mem_filter]
  exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,h ⟨hh.2.1.le,hh.2.2.le⟩⟩,hh.2⟩⟩

def windowBound (p : Parameters) (U : ℕ → ℝ → ℝ) (D : ℕ → Finset ℝ)
    (I : Set ℝ) (F : ℝ → ℝ) (a b : ℝ) :=
  ∃ N : ℕ, ∀ᶠ n in atTop, ∀ w : ℝ, 0 ≤ w →
    tangent w (∫ x in Ioc a b, F x) (((inside (inRegion (D n) I) a b).card:ℝ) + N) ≤
      720 * ∫ x in Ioc a b, I.indicator (lost p (U n)) x

theorem PieceSequence.join_window (s : PieceSequence p T U Hs D) (hI : MeasurableSet I) (hi : Integrable F)
    (hat : a < t) (htb : t < b) (hl : windowBound p U D I F a t)
    (hr : windowBound p U D I F t b) : windowBound p U D I F a b := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  refine ⟨l+r,?_⟩
  filter_upwards [hl,hr] with n hn hn'
  intro w hw
  have hu := (sum_inside (inRegion (D n) I) a b t).resolve_right (not_not.mpr ⟨hat.le,htb.le⟩)
  have hm : ((inside (inRegion (D n) I) a t).card:ℝ) + (inside (inRegion (D n) I) t b).card ≤
      (inside (inRegion (D n) I) a b).card := by exact_mod_cast hu
  have hj := (s.gap n).1.indicator hI
  rw [← Ioc_union_Ioc_eq_Ioc hat.le htb.le,setIntegral_union
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi.integrableOn hi.integrableOn,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hj.integrableOn hj.integrableOn, mul_add]
  refine le_trans ?_ (add_le_add (hn w hw) (hn' w hw))
  unfold tangent
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hm (pow_nonneg hw 5)]

theorem PieceSequence.empty_window (s : PieceSequence p T U Hs D)
    (hh : ∀ x ∈ Ioc a b, F x = 0) : windowBound p U D I F a b := by
  refine ⟨0,.of_forall fun n w hw => ?_⟩
  have hz : (∫ x in Ioc a b, F x) = 0 := setIntegral_eq_zero_of_forall_eq_zero hh
  have hm : 0 ≤ ∫ x in Ioc a b, I.indicator (lost p (U n)) x := setIntegral_nonneg measurableSet_Ioc
    (fun x _ => indicator_nonneg (fun x _ => (s.gap n).2.1 x) x)
  rw [hz,tangent,mul_zero,zero_sub]
  exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)


theorem window_of_subset (h : Icc a b ⊆ I) (hu : pieceBound p U D F a b) :
    windowBound p U D I F a b := by
  obtain ⟨N,hN⟩ := hu
  refine ⟨N,?_⟩
  filter_upwards [hN] with n hn
  intro w hw
  have he : (∫ x in Ioc a b, I.indicator (lost p (U n)) x) =
      ∫ x in Ioc a b, lost p (U n) x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact indicator_of_mem (h (Ioc_subset_Icc_self hx)) _
  rw [he,region_inside _ h]
  exact hn w hw

end Wits.Gaussian.V14

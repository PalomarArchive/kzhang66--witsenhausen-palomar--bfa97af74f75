/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14SumIntervals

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

def inside (C : Finset ℝ) (a b : ℝ) := C.filter (fun x => a < x ∧ x < b)

def affineAway (S : ℝ → ℝ) (C : Finset ℝ) :=
  ∀ a b : ℝ, a < b → inside C a b = ∅ →
    ∃ u v : ℝ, ∀ x ∈ Ioo a b, S x = u+v*x

theorem rate_nn (p : Parameters) (hn : K.Nonempty) (hk : K ⊆ clear T)
    (he : ε ∈ Ioo (0:ℝ) 1) : 0 ≤ cellRate p T K ε := by
  have hp := (price_slack p hn hk he).1
  unfold cellRate
  rw [show (1-ε)^3 = (1-ε)^2 * (1-ε) by ring,mul_assoc ((1-ε)^2)]
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hp) (sq_nonneg _)) (by norm_num)

theorem open_cell (hs : shortBound p T S K ε δ)
    (hab : a < b) (hk : Icc a b ⊆ K) (hl : b-a ≤ δ)
    (ha : ∃ u v : ℝ, ∀ x ∈ Ioo a b, S x = u+v*x) :
    cellRate p T K ε * (b-a)^5 ≤ ∫ x in Ioc a b, lost p S x := by
  obtain ⟨u,v,hu⟩ := ha
  let c := (a+b)/2
  have hm (z) (hz : z ∈ span (b-a)) : c+z ∈ K := by
    obtain ⟨hl,hr⟩ := hz
    exact hk ⟨by unfold c;linarith, by unfold c;linarith⟩
  have h : ∀ᵐ z ∂volume.restrict (span (b-a)), S (c+z) = (u+v*c)+v*z := by
    unfold span
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    obtain ⟨hl,hr⟩ := hz
    rw [hu _ ⟨by unfold c;linarith, by unfold c;linarith⟩]
    ring
  have hr := hs c (b-a) (u+v*c) v (sub_pos.mpr hab) hl hm h
  rw [show c-(b-a)/2=a by unfold c;ring,show c+(b-a)/2=b by unfold c;ring,
    integral_Icc_eq_integral_Ioc] at hr
  exact hr

theorem first_cut (hn : (inside C a b).Nonempty) :
    ∃ t ∈ Ioo a b, inside C a t = ∅ ∧
      (inside C t b).card < (inside C a b).card := by
  let F := inside C a b
  let t := F.min' hn
  have ht : t ∈ F := F.min'_mem hn
  obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp ht
  refine ⟨t,⟨hl,hr⟩,Finset.eq_empty_iff_forall_notMem.mpr ?_, Finset.card_lt_card ⟨?_,?_⟩⟩
  · intro x hx
    obtain ⟨hx',h1,h2⟩ := Finset.mem_filter.mp hx
    exact not_le.mpr h2 (F.min'_le x (Finset.mem_filter.mpr ⟨hx',h1,h2.trans hr⟩))
  · intro x hx
    obtain ⟨hx',h1,h2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx',hl.trans h1,h2⟩
  · intro he
    exact lt_irrefl t (Finset.mem_filter.mp (he ht)).2.1

end Wits.Gaussian.V14

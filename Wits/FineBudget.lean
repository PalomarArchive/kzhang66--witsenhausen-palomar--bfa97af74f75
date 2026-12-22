/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineSupply

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {C d f W e : ℝ} {I J : Set ℝ} {M : ℕ}

def bill (p : Parameters) (T : ℝ → ℝ) (a b : ℝ) := ∫ x in Ioc a b, mass p T x
theorem bill_nn (ht : T ∈ p.canonical) (a b : ℝ) : 0 ≤ bill p T a b :=
  integral_nonneg (mass_nn ht)
theorem bill_link (ht : T ∈ p.canonical) (ha : a ≤ m) (hb : m ≤ b) :
    bill p T a b = bill p T a m + bill p T m b := by
  have hi := mass_integrable ht
  unfold bill
  rw [← Ioc_union_Ioc_eq_Ioc ha hb, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc hi.integrableOn hi.integrableOn]

theorem unit_budget (ht : T ∈ p.canonical) (hab : a ≤ b)
    (hc : Icc a b ⊆ clear T)
    (hd : ∀ z ∈ Icc a b, deriv T z ≤ d) (hf : ∀ z ∈ Icc a b, dens p z ≤ f)
    (hw : 0 ≤ W) (hk : f*d ≤ W^3) (hw' : ∀ z ∈ Icc a b, W-e ≤ mass p T z) :
    Supply p T (Ioc a b) (bill p T a b + e*(b-a)) := by
  have hg : CellBound p T (fun x => f*d*x) a b := by
    intro u v hu h hv
    have hsub := Icc_subset_Icc hu hv
    exact one_regular ht h (Subset.trans hsub hc) (fun z hz => hd _ (hsub hz))
      (fun z hz => hf _ (hsub hz))
  have h1 : (b-a)^2*(f*d*b-f*d*a) ≤ ((b-a)*W)^3 := by
    linarith only [mul_le_mul_of_nonneg_left hk (pow_nonneg (sub_nonneg.mpr hab) 3)]
  apply (supply_of_cells ht hg hab (mul_nonneg (sub_nonneg.mpr hab) hw) h1).increase
  have h2 : (∫ _x in Ioc a b, W-e) ≤ bill p T a b := by
    apply setIntegral_mono_on ((integrableOn_const (ne_of_lt (by simp))))
      (mass_integrable ht).integrableOn measurableSet_Ioc
    exact fun z hz => hw' z (Ioc_subset_Icc_self hz)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hab,smul_eq_mul] at h2
  linarith

theorem budget_local (ht : T ∈ p.canonical) (hx : x ∈ clear T) (he : 0 < e) :
    ∃ l u, x ∈ Ioo l u ∧ ∀ a b, l < a → a ≤ b → b < u →
      Supply p T (Ioc a b) (bill p T a b + e*(b-a)) := by
  let W := mass p T x + e/2
  have hm := mass_pos p hx
  have hw : mass p T x < W := by unfold W; linarith
  have h3 : dens p x * deriv T x < W^3 := by
    rw [← mass_cube p hx]
    exact pow_lt_pow_left₀ hw hm.le (by decide)
  have hf : Continuous (fun t : ℝ => (dens p x+t)*(deriv T x+t)) := by fun_prop
  have ha : ∀ᶠ t in 𝓝[>] (0:ℝ), (dens p x+t)*(deriv T x+t) < W^3 :=
    hf.continuousWithinAt.eventually (gt_mem_nhds (by simpa using h3))
  have h0 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hs,hpos⟩ := (ha.and h0).exists
  have hl : ∀ᶠ y in 𝓝 x, y ∈ clear T ∧ deriv T y ≤ deriv T x+t ∧
      dens p y ≤ dens p x+t ∧ W-e ≤ mass p T y := by
    filter_upwards [(clear_open T).mem_nhds hx,
      hx.1.deriv.continuousAt.eventually (gt_mem_nhds (lt_add_of_pos_right (deriv T x) hpos)),
      (d_cont p).continuousAt.eventually (gt_mem_nhds (lt_add_of_pos_right (dens p x) hpos)),
      (mass_cont p hx).eventually (lt_mem_nhds (show W-e < mass p T x by unfold W;linarith))]
      with y hy h1 h2 h4
    exact ⟨hy,le_of_lt h1,le_of_lt h2,le_of_lt h4⟩
  obtain ⟨l,u,hx',hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hl
  refine ⟨l,u,hx',?_⟩
  intro a b ha hab hb
  have hsub : Icc a b ⊆ Ioo l u := fun y hy => ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩
  exact unit_budget ht hab (fun _ h => (hlu (hsub h)).1)
    (fun _ h => (hlu (hsub h)).2.1) (fun _ h => (hlu (hsub h)).2.2.1)
    (hm.trans hw).le hs.le (fun _ h => (hlu (hsub h)).2.2.2)

end Wits.Gaussian.Fine

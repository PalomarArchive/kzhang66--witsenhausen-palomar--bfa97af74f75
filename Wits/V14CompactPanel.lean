/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14RoughRate

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Central Fine Function V13.Inverse V13.Refit
variable {p : Parameters} {a b l t v x y q ε c d z r w N : ℝ} {S T P : ℝ → ℝ}
variable {n i j m : ℕ} {C D : Finset ℝ}

theorem open_rate (ht : T ∈ p.canonical) (hab : a < b) (hk : Ioo a b ⊆ clear T) :
    panelRate p T a b (active p T a b) := by
  intro y hy
  let ε := (y - active p T a b)/2880
  have he : 0 < ε := div_pos (sub_pos.mpr hy) (by norm_num)
  obtain ⟨l,r,hal,hlr,hrb,hk',h1,h2⟩ := trim_edges ht hab hk he
  have hh := panelRate.join ht hal (hlr.trans hrb)
    (cheap_edge ht hal h1 he)
    (panelRate.join ht hlr hrb (regular_rate ht hlr hk') (cheap_edge ht hrb h2 he))
  have h0 : active p T l r ≤ active p T a b := by
    rw [active_add ht hal.le (hlr.trans hrb).le,active_add ht hlr.le hrb.le]
    linarith only [active_nn ht a l,active_nn ht r b]
  exact hh _ (by unfold ε;linarith)

theorem finite_rate {a : ℝ} (ht : T ∈ p.canonical) (hab : a < b)
    (hk : ∀ x ∈ Ioo a b, x ∉ C → x ∈ clear T) :
    panelRate p T a b (active p T a b) := by
  by_cases hh : (inside C a b).Nonempty
  · obtain ⟨l,⟨hal,hlb⟩,he,hn⟩ := first_cut hh
    have hL : Ioo a l ⊆ clear T := fun _ hx =>
      hk _ ⟨hx.1,hx.2.trans hlb⟩ (fun h => no_cut he hx h)
    have hR := finite_rate ht hlb
      (fun x hx => hk x ⟨hal.trans hx.1,hx.2⟩)
    rw [active_add ht hal.le hlb.le]
    exact panelRate.join ht hal hlb (open_rate ht hal hL) hR
  · have he := Finset.not_nonempty_iff_eq_empty.mp hh
    exact open_rate ht hab (fun _ hx => hk _ hx fun h => no_cut he hx h)
termination_by (inside C a b).card
decreasing_by exact hn

theorem compact_rate (ht : T ∈ p.canonical) (hab : a < b) :
    panelRate p T a b (active p T a b) := by
  have hf := clear_local ht a b
  apply finite_rate (C := hf.toFinset) ht hab
  exact fun x hx hn => by_contra fun hc =>
    hn (hf.mem_toFinset.mpr ⟨Ioo_subset_Icc_self hx,hc⟩)

theorem active_total (ht : T ∈ p.canonical) (a b : ℝ) :
    active p T a b ≤ V13.Design.Mesh.massW p T :=
  setIntegral_le_integral (finite_weight ht).1
    ((clear_ae ht).mono fun _ hx => (weight_regular p hx).1)

end Wits.Gaussian.V14

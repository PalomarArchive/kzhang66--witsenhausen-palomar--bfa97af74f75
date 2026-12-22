/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14BranchUpper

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

def panelAt (p : Parameters) (T : ℝ → ℝ) (a b y N : ℝ) :=
  ∃ S C, Panel a b (rightLim T a) (leftLim T b) S C ∧
    (C.card:ℝ)+1 ≤ N*y ∧ N^4*(∫ x in Ioc a b, panelLoss p T T S x) ≤ y/720

def panelRate (p : Parameters) (T : ℝ → ℝ) (a b w : ℝ) :=
  ∀ y > w, ∀ᶠ N : ℝ in atTop, panelAt p T a b y N

theorem panelAt.join (ht : T ∈ p.canonical) (hal : a < l) (hlb : l < b)
    (h1 : panelAt p T a l y N) (h2 : panelAt p T l b z N) :
    panelAt p T a b (y+z) N := by
  obtain ⟨S,C,hs,hc,hu⟩ := h1
  obtain ⟨P,D,hp,hd,hv⟩ := h2
  have hr := V13.Tail.self_best ht
  have hh := hr.strict.monotone.leftLim_le_rightLim (le_refl l)
  refine ⟨_,_,hs.join hp hal hlb hh,?_,?_⟩
  · have he : ((newCuts l C D).card:ℝ)+1 ≤ (C.card+1:ℝ)+(D.card+1:ℝ) := by
      exact_mod_cast new_count l C D
    rw [mul_add]
    exact he.trans (add_le_add hc hd)
  rw [splice_integral hr hs hp hal hlb hh,mul_add,add_div]
  exact add_le_add hu hv

theorem panelRate.join (ht : T ∈ p.canonical) (hal : a < l) (hlb : l < b)
    (h1 : panelRate p T a l y) (h2 : panelRate p T l b z) :
    panelRate p T a b (y+z) := by
  intro v hv
  obtain ⟨q,hq,hh⟩ := exists_between (show y < v-z by linarith)
  filter_upwards [h1 q hq,h2 (v-q) (by linarith)] with N h1' h2'
  simpa only [add_sub_cancel] using panelAt.join ht hal hlb h1' h2'

theorem active_add (ht : T ∈ p.canonical) (hal : a ≤ l) (hlb : l ≤ b) :
    active p T a b = active p T a l + active p T l b := by
  have hi := (finite_weight ht).1
  unfold active
  rw [← Ioc_union_Ioc_eq_Ioc hal hlb,setIntegral_union
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi.integrableOn hi.integrableOn]

theorem clear_traces (ht : T ∈ p.canonical) (hx : x ∈ clear T) :
    leftLim T x = T x ∧ rightLim T x = T x := by
  have hm := (V13.Tail.self_best ht).strict.monotone
  exact ⟨tendsto_nhds_unique (hm.tendsto_leftLim x)
    (hx.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
    tendsto_nhds_unique (hm.tendsto_rightLim x)
    (hx.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩

end Wits.Gaussian.V14

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14OuterCount
public import Wits.V14CompactPanel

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

open V13.Design
theorem growing_rate (ht : T ∈ p.canonical) (hz : Mesh.massW p T < z) :
    ∃ w < z, ∀ᶠ m : ℕ in atTop, panelAt p T (-cutoff m) (cutoff m) w ((m:ℝ)/z) := by
  let ε := (z-Mesh.massW p T)/1442
  have he : 0 < ε := div_pos (sub_pos.mpr hz) (by norm_num)
  have hz' := (W_nonneg ht).trans_lt hz
  obtain ⟨a,b,hab,ha,hb⟩ := choose_core ht he
  have h0 := compact_rate ht hab _ ((active_total ht a b).trans_lt
    (lt_add_of_pos_right _ he))
  refine ⟨720*ε + (Mesh.massW p T+ε) + 720*ε,by unfold ε;linarith,?_⟩
  filter_upwards [outer_panels ht hz' he hab ha hb,(scale_top hz').eventually h0]
    with m hm hm'
  obtain ⟨h1,h2,h3,h4⟩ := hm
  exact panelAt.join ht (h1.trans hab) h2 (panelAt.join ht h1 hab h3 hm') h4

theorem scale_cost (hz : 0 < z) (hw : w < z)
    (hx : ((m:ℝ)/z)^4*x ≤ w/720) : (m:ℝ)^4*x ≤ z^5/720 := by
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hz 4)] at hx
  linarith only [hx,mul_lt_mul_of_pos_right hw (pow_pos hz 4)]

theorem growing_budget (ht : T ∈ p.canonical) (hz : Mesh.massW p T < z) :
    ∀ᶠ m : ℕ in atTop, ∃ S C,
      Panel (-cutoff m) (cutoff m) (rightLim T (-cutoff m)) (leftLim T (cutoff m)) S C ∧
      C.card+3 ≤ m ∧
      (m:ℝ)^4 * (∫ x in Ioc (-cutoff m) (cutoff m), panelLoss p T T S x) ≤ z^5/720 := by
  obtain ⟨w,hw,h⟩ := growing_rate ht hz
  have hz' := (W_nonneg ht).trans_lt hz
  have h0 := (scale_top hz').atTop_mul_const (sub_pos.mpr hw)
  filter_upwards [h,h0.eventually (eventually_ge_atTop 2)] with m hm he
  obtain ⟨S,C,hs,hc,hp⟩ := hm
  refine ⟨S,C,hs,?_,scale_cost hz' hw hp⟩
  have hh := div_mul_cancel₀ (m:ℝ) hz'.ne'
  have hu : (C.card:ℝ)+3 ≤ (m:ℝ) := by linarith only [hc,he,hh]
  exact_mod_cast hu

end Wits.Gaussian.V14

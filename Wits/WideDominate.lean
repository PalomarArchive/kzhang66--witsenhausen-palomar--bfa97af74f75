/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideSpacing

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {g : Set ℝ} {e : ℝ → ℝ} {c L ρ σ : ℝ} {i j : ℕ}
variable {δ β : ℝ}

theorem bound_once (m : ℕ) (hf : Test F B)
    (hs : apart β δ d g e) (hg : MeasurableSet g) (he : Measurable e)
    (hb : (count m:ℝ) ≤ β) (hl : δ+width m < pitch m) (hu : count m * pitch m < d) :
    (∫ x in g, F (x,e x) ∂noise) ≤ area F (blur m)/(4-2/(count m:ℝ)) := by
  obtain ⟨hw,hw',hL,ht,_,hx⟩ := width_facts m
  have hc : (0:ℝ) < count m := by unfold count; positivity
  have hp := hw.trans hw'
  rw [← hx,le_div_iff₀ (by positivity),mul_comm]
  exact stack_bound hs hf hg he (hc.trans_le hb) hp hl hu (hp.trans_le hL) ht hw
    (hw'.le.trans hL) (shift_small m hb)

def upperAt (X : ℕ → ℝ) (v : ℝ) := ∀ r > v, ∀ᶠ n in atTop, X n < r
def lowerAt (X : ℕ → ℝ) (v : ℝ) := ∀ r < v, ∀ᶠ n in atTop, r < X n

theorem dominates {β δ d : ℕ → ℝ} {g : ℕ → Set ℝ} {e : ℕ → ℝ → ℝ}
    (hs : ∀ᶠ n in atTop, apart (β n) (δ n) (d n) (g n) (e n))
    (hg : ∀ n, MeasurableSet (g n)) (he : ∀ n, Measurable (e n))
    (hb : Tendsto β atTop atTop) (hδ : Tendsto δ atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 4))
    (hf : Test F B) :
    upperAt (fun n => ∫ x in g n, F (x,e n x) ∂noise) (area F 0 / 4) := by
  intro r hr
  obtain ⟨m,hm⟩ := ((density_limit hf).eventually (gt_mem_nhds hr)).exists
  have hw := (width_facts m).2.1
  filter_upwards [hs,hb.eventually (eventually_ge_atTop (count m:ℝ)),
    hδ.eventually (gt_mem_nhds (sub_pos.mpr hw)),
    hd.eventually (lt_mem_nhds (width_facts m).2.2.2.2.1)] with n hn hβ hδ' hd'
  exact (bound_once m hf hn (hg n) (he n) hβ (lt_sub_iff_add_lt.mp hδ') hd').trans_lt hm

end Wits.Gaussian.Wide

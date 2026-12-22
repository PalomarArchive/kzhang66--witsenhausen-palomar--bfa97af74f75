/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14GrowingPanel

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
theorem sharp_fixed (ht : T ∈ p.canonical) (hy : coeff p T < y) :
    ∀ᶠ m : ℕ in atTop,
      ∃ S C, Admissible p.source S (p.fit T) ∧ affineAway S C ∧ C.card < m ∧
        Monotone S ∧ (m:ℝ)^4 * (p.cost S (p.fit T) - p.optimum) < y := by
  have hL : Continuous (fun z : ℝ => z^5/720) := by fun_prop
  have hz' : Tendsto (fun z : ℝ => z^5/720) (𝓝[>] (Mesh.massW p T)) (𝓝 (coeff p T)) :=
    hL.continuousWithinAt.tendsto
  obtain ⟨z,hz,hl⟩ := ((show ∀ᶠ z in 𝓝[>] (Mesh.massW p T), Mesh.massW p T < z from
    self_mem_nhdsWithin).and (hz'.eventually_lt_const hy)).exists
  have hu := (vanishes p (2*p.σ)).eventually_lt_const (sub_pos.mpr hl)
  have h := V13.Tail.self_best ht
  filter_upwards [growing_budget ht hz,hu] with m hm hx
  obtain ⟨S,C,hs,hc,hp⟩ := hm
  refine ⟨S,_,V11.fitted_cross (hs.signal p) h.input,hs.extend,?_,hs.inc,?_⟩
  · have h1 := Finset.card_insert_le (-cutoff m) (insert (cutoff m) C)
    have h2 := Finset.card_insert_le (cutoff m) C
    omega
  have hv := (edge_bound h (signal_size ht) hs).trans_lt hx
  rw [← ht.2.1,split_gap h (hs.signal p) m,mul_add]
  linarith only [hp,hv]

theorem upper_design (p : Parameters) : upperDesign p := by
  intro T ht
  refine ⟨(finite_weight ht).1,fun y hy => ?_⟩
  filter_upwards [sharp_fixed ht hy] with m hm
  obtain ⟨S,C,hS,hC,hc,hs,h⟩ := hm
  exact ⟨S,p.fit T,C,hS,hC,hc,hs,h⟩

end Wits.Gaussian.V14

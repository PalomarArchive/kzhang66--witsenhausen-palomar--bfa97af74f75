/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteTheorem
public import Wits.Qualitative
public import Wits.AffineRigidity

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
variable {p : Parameters} {T S h : ℝ → ℝ}
open Trace

theorem contact_at_continuity (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    {x : ℝ} (hc : ContinuousAt S x) : T x = leftSignal T x := by
  have hr : S x = T x :=
    tendsto_nhds_unique_of_frequently_eq (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (ht.2.2 x) (p.freq_right he x)
  have hm := mono_choice p.Kpos (canonical_policy ht).opt
  have ht' : Tendsto T (𝓝[<] x) (𝓝 (leftSignal T x)) := hm.tendsto_nhdsLT x
  rw [← hr]
  apply tendsto_nhds_unique_of_frequently_eq (hc.tendsto.mono_left nhdsWithin_le_nhds) ht'
  intro hbad
  obtain ⟨u,hu',hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hbad
  have hz : p.source (Ioo u x) = 0 := measure_mono_null hsub (ae_iff.mp he)
  have hz' := gaussianReal_absolutelyContinuous' 0 p.Vpos hz
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz'
  exact not_le_of_gt (sub_pos.mpr (show u < x from hu')) hz'

theorem essential_discontinuities (hk : p.k ≤ 0.21) (hs : 4.99 ≤ p.σ)
    (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T) :
    ∀ᶠ s : ℝ in atTop,
      (∃ r ∈ Ioo s (2*s), ¬ ContinuousAt S r) ∧
      (∃ r ∈ Ioo (-2*s) (-s), ¬ ContinuousAt S r) := by
  have hn (r : ℝ) (hr : 1.075/p.σ^2*|r| < T r-leftSignal T r) : ¬ ContinuousAt S r := by
    intro hc
    rw [contact_at_continuity ht he hc, sub_self] at hr
    exact (not_lt.mpr (by positivity)) hr
  filter_upwards [theorem_3_2 hk hs ht] with s h1
  obtain ⟨⟨u,hu,he1⟩,⟨v,hv,he2⟩⟩ := h1
  exact ⟨⟨u,hu,hn u he1⟩,⟨v,hv,hn v he2⟩⟩

theorem no_affine_cell (hk : p.k ≤ 0.21) (hs : 4.99 ≤ p.σ)
    (ha : Admissible p.source S h) (ho : p.cost S h = p.optimum)
    {l u : ℝ} (hl : l < u) (a b : ℝ) :
    ¬ (∀ᵐ x ∂p.source, x ∈ Ioo l u → S x = a+b*x) := by
  intro he
  obtain ⟨_,_,he'⟩ := p.affine_rigidity ha ho hl he
  obtain ⟨r,hf,hr⟩ := p.exact_optimal_rep ha ho
  obtain ⟨_,⟨x,_,hx⟩,_⟩ := (essential_discontinuities hk hs (p.in_canonical hf).1
    (he'.symm.trans hr.1)).exists
  exact hx (continuousAt_const.mul continuousAt_id)

theorem positive_gain_gap (hk : p.k ≤ 0.21) (hs : 4.99 ≤ p.σ) (L : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S h, Admissible p.source S h → gain L S →
      p.optimum + δ ≤ p.cost S h := by
  apply p.fixed_gain_gap L
  intro r ho
  have he : p.fit (p.T r) = p.d r := (p.optimal_receiver ho).symm
  have ht : p.T r ∈ p.canonical := by
    unfold canonical
    simp only [mem_setOf,he]
    exact ⟨(p.decoded r).1,ho,right_continuous p.Kpos
      (p.decoded_smooth r).1.continuous (p.signal_last r)⟩
  obtain ⟨_,⟨x,_,hx⟩,_⟩ := (essential_discontinuities hk hs ht
    (EventuallyEq.rfl : p.T r =ᵐ[p.source] p.T r)).exists
  exact ⟨x,hx⟩

end Wits.Gaussian.Remote

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainSeries

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 480000
open Central
open Trace Dual
variable {p : Parameters} {T : ℝ → ℝ}

theorem section_aux {f : ℝ → ℝ → ℝ} (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2))
    (c : ℝ) : Continuous (f c) :=
  hf.comp ((continuous_const (y := c) : Continuous (fun _ : ℝ => c)).prodMk (continuous_id : Continuous (id : ℝ → ℝ)))

theorem section_cont (ht : T ∈ p.canonical) (c : ℝ) : Continuous (charge p T c) :=
  section_aux (f := charge p T) (charge_cont ht) c

theorem term_pos (ht : T ∈ p.canonical) (c : jumps T) : 0 < term p T c := by
  rw [piece ht c]
  have hx : leftSignal T c.1 < T c.1 := c.2
  apply intervalIntegral.integral_pos hx (section_cont ht _).continuousOn (fun v _ => charge_nn ht _ v)
  by_contra! he
  have hd : 0 < dens p c.1 := gaussianPDFReal_pos _ _ _ p.Vpos
  have h0 := (Remote.canonical_policy ht).opt
  have ho (v : ℝ) (hv : v ∈ Icc (leftSignal T c.1) (T c.1)) :
      Opt (p.k^2) (R (p.fit T)) c.1 v := by
    have hu := he v hv
    unfold charge at hu
    exact fun w => (sub_nonpos.mp (nonpos_of_mul_nonpos_right hu hd)).trans (h0 c.1 w)
  have ha : ∀ v, AnalyticAt ℝ (R (p.fit T)) v := by
    obtain ⟨s,hs,rfl⟩ := p.canonical_stream ht
    rw [(p.in_canonical hs).2]
    exact p.signal_analytic_risk _
  let g := inverseState (p.k^2) (R (p.fit T))
  have hg : AnalyticOnNhd ℝ g univ := fun x _ => analytic_state _ ha x
  have hh : ∃ᶠ v in 𝓝[≠] (leftSignal T c.1), g v = c.1 := by
    intro hn
    obtain ⟨t,ht',hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (nhdsGT_le_nhdsNE _ hn)
    obtain ⟨u,hu,hu'⟩ := exists_between (lt_min ht' hx)
    exact hs ⟨hu,(lt_min_iff.mp hu').1⟩ (inverse_state p.Kpos ha
      (ho u ⟨hu.le,(lt_min_iff.mp hu').2.le⟩))
  have hid : g = (fun _ => c.1) := hg.eq_of_frequently_eq analyticOnNhd_const hh
  have h1 : g (T (c.1+1)) = c.1+1 := inverse_state p.Kpos ha (h0 _)
  rw [hid] at h1
  linarith

theorem coeff_positive (ht : T ∈ p.canonical) :
    0 < coeff p T ↔ (jumps T).Nonempty := by
  constructor
  · intro hp
    by_contra hn
    have h0 : term p T = 0 := funext (fun c => False.elim (hn ⟨_,c.2⟩))
    rw [B_eq ht,h0,Pi.zero_def,tsum_zero] at hp
    exact lt_irrefl _ hp
  rintro ⟨x,hx⟩
  let c : jumps T := ⟨x,hx⟩
  apply (term_pos ht c).trans_le
  apply ge_of_tendsto (show Tendsto (fun s : Finset (jumps T) => ∑ i ∈ s, term p T i) atTop (𝓝 (coeff p T)) from coefficient_series ht)
  filter_upwards [eventually_ge_atTop ({c} : Finset (jumps T))] with s hs
  exact Finset.single_le_sum (fun i _ => term_nn ht i) (hs (Finset.mem_singleton_self c))

end Wits.Gaussian.Gain

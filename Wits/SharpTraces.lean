/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpThin

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}

open Central
theorem straddle (p : Parameters) (x : ℝ) :
    Tendsto (fun z => quant p z.2) (thin (rankP p x)) (𝓝[<] x) ∧
    Tendsto (fun z => quant p (z.2+z.1)) (thin (rankP p x)) (𝓝[≥] x) := by
  have hi := rank_mem p x
  have hc : Tendsto (quant p) (𝓝 (rankP p x)) (𝓝 x) := by
    simpa only [quant_rank] using (quant_ct p hi).tendsto
  have hl := tendsto_nhdsWithin_iff.mp (thin_bounds (rankP p x)).1
  have hr := tendsto_nhdsWithin_iff.mp (thin_bounds (rankP p x)).2
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨hc.comp hl.1,?_⟩
    filter_upwards [hl.1.eventually (isOpen_Ioo.mem_nhds hi),hl.2] with z hz hz'
    exact (rank_strict p).lt_iff_lt.mp (by rw [rank_quant p hz];exact hz')
  refine tendsto_nhdsWithin_iff.mpr ⟨hc.comp hr.1,?_⟩
  filter_upwards [hr.1.eventually (isOpen_Ioo.mem_nhds hi),hr.2] with z hz hz'
  exact (rank_strict p).le_iff_le.mp (by rw [rank_quant p hz];exact hz')

theorem thin_traces (ht : T ∈ p.canonical) (x : ℝ) :
    Tendsto (fun z => T (quant p z.2)) (thin (rankP p x)) (𝓝 (leftSignal T x)) ∧
    Tendsto (fun z => T (quant p (z.2+z.1))) (thin (rankP p x)) (𝓝 (T x)) := by
  have hc : Tendsto T (𝓝[≥] x) (𝓝 (T x)) := by
    rw [← Ioi_insert,nhdsWithin_insert,tendsto_sup]
    exact ⟨tendsto_pure_nhds ..,ht.2.2 x⟩
  exact ⟨((target ht).inc.monotone.tendsto_nhdsLT x).comp (straddle p x).1,
    hc.comp (straddle p x).2⟩

theorem thin_slope (p : Parameters) (x : ℝ) :
    Tendsto (fun z => (quant p (z.2+z.1)-quant p z.2)/z.1) (thin (rankP p x))
      (𝓝 (dens p x)⁻¹) := by
  have hi := rank_mem p x
  have hl := tendsto_nhdsWithin_iff.mp (straddle p x).1
  have hr := tendsto_nhdsWithin_iff.mp (straddle p x).2
  have hv := tendsto_nhdsWithin_iff.mp (thin_bounds (rankP p x)).1
  have hw := tendsto_nhdsWithin_iff.mp (thin_bounds (rankP p x)).2
  have hc : Continuous (dens p) := by unfold dens gaussianPDFReal;fun_prop
  have hp : 0 < dens p x := gaussianPDFReal_pos _ _ _ p.Vpos
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨r,hr',hh⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp ((hc.tendsto x).inv₀ hp.ne') ε he)
  filter_upwards [hl.2,hr.2,hl.1.eventually (lt_mem_nhds (sub_lt_self x hr')),
    hr.1.eventually (gt_mem_nhds (lt_add_of_pos_right x hr')),
    hv.1.eventually (isOpen_Ioo.mem_nhds hi),hw.1.eventually (isOpen_Ioo.mem_nhds hi)]
    with z h1 h2 h3 h4 h5 h6
  have hh1 : quant p z.2 < x := h1
  have hh2 : x ≤ quant p (z.2+z.1) := h2
  obtain ⟨y,hy,hd⟩ := exists_hasDerivAt_eq_slope (rankP p) (dens p) (hh1.trans_le hh2)
    (rank_cont p).continuousOn (fun x _ => rank_D p x)
  have hb : dist y x < r := by
    rw [Real.dist_eq,abs_lt]
    change x-r < quant p z.2 at h3
    change quant p (z.2+z.1) < x+r at h4
    constructor <;> linarith [hy.1,hy.2]
  rw [rank_quant p h6,rank_quant p h5,add_sub_cancel_left] at hd
  have hz := hh hb
  rw [hd,inv_div] at hz
  exact hz

end Wits.Gaussian.Sharp

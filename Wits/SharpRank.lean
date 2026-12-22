/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpLaw
public import Wits.ResolutionCDF

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}

open Resolution Central
def rankP (p : Parameters) (x : ℝ) := F (x/p.σ)
def unitI := Ioo (0:ℝ) 1
theorem rank_mem (p : Parameters) (x : ℝ) : rankP p x ∈ unitI := F_range _
theorem rank_strict (p : Parameters) : StrictMono (rankP p) :=
  fun _ _ h => F_strict ((div_lt_div_iff_of_pos_right p.hs).mpr h)
theorem rank_range (p : Parameters) : range (rankP p) = unitI := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩;exact rank_mem p x
  intro u hu
  obtain ⟨y,rfl⟩ := F_surj hu.1 hu.2
  exact ⟨y*p.σ,by rw [rankP,mul_div_cancel_right₀ _ p.hs.ne']⟩
theorem rank_D (p : Parameters) (x : ℝ) : HasDerivAt (rankP p) (dens p x) x := by
  have h := (F_deriv (x/p.σ)).comp x ((hasDerivAt_id' x).div_const p.σ)
  have hσ := p.hs
  suffices he : dens p x = TableBound.bell (x/p.σ)*(1/p.σ) by rw [he];exact h
  have hd : dens p x = (√(2*Real.pi*p.σ^2))⁻¹*Real.exp (-x^2/(2*p.σ^2)) := by
    unfold dens gaussianPDFReal;rw [sub_zero];rfl
  rw [hd]
  simp only [TableBound.bell,gaussianPDFReal,NNReal.coe_one,sub_zero,
    mul_one,Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_sq hσ.le]
  rw [show -(x/p.σ)^2/2 = -x^2/(2*p.σ^2) by field_simp;try left;ring]
  field_simp
theorem rank_cont (p : Parameters) : Continuous (rankP p) :=
  continuous_iff_continuousAt.mpr (fun x => (rank_D p x).continuousAt)

def quant (p : Parameters) : ℝ → ℝ :=
  (Ioo (0:ℝ) 1).piecewise (Function.invFun (rankP p)) (fun _ => 0)

theorem quant_rank (p : Parameters) (x : ℝ) : quant p (rankP p x) = x := by
  rw [quant,piecewise_eq_of_mem _ _ _ (show rankP p x ∈ Ioo 0 1 from rank_mem p x)]
  exact Function.leftInverse_invFun (rank_strict p).injective x

theorem rank_quant (p : Parameters) (hu : u ∈ unitI) : rankP p (quant p u) = u := by
  rw [← rank_range p] at hu
  obtain ⟨y,rfl⟩ := hu
  rw [quant_rank]

theorem quant_ct (p : Parameters) (hu : u ∈ unitI) : ContinuousAt (quant p) u := by
  have h0 := rank_quant p hu
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hb : rankP p a < u := (rank_strict p ha).trans_eq h0
    filter_upwards [lt_mem_nhds hb,isOpen_Ioo.mem_nhds hu] with v hv hv'
    exact (rank_strict p).lt_iff_lt.mp (by rw [rank_quant p hv'];exact hv)
  intro a ha
  have hb : u < rankP p a := h0.symm.trans_lt (rank_strict p ha)
  filter_upwards [gt_mem_nhds hb,isOpen_Ioo.mem_nhds hu] with v hv hv'
  exact (rank_strict p).lt_iff_lt.mp (by rw [rank_quant p hv'];exact hv)
theorem quant_D (p : Parameters) (x : ℝ) :
    HasDerivAt (quant p) (dens p x)⁻¹ (rankP p x) := by
  have hi := rank_mem p x
  refine HasDerivAt.of_local_left_inverse (quant_ct p hi)
    (by rw [quant_rank];exact rank_D p x) (gaussianPDFReal_pos _ _ _ p.Vpos).ne' ?_
  filter_upwards [isOpen_Ioo.mem_nhds hi] with y hy using rank_quant p hy

theorem quant_meas (p : Parameters) : Measurable (quant p) := by
  apply ContinuousOn.measurable_piecewise _ continuous_const.continuousOn measurableSet_Ioo
  have hc : ContinuousOn (quant p) (Ioo 0 1) :=
    fun _ h => (quant_ct p h).continuousWithinAt
  exact hc.congr (fun x hx => (piecewise_eq_of_mem _ _ _ hx).symm)

end Wits.Gaussian.Sharp

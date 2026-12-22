/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Identification
public import Wits.Running

@[expose] public section
/- The two formulas after Corollary 4.4 and the two limits after Eq. (4.12). -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Gaussian.Parameters
open Search
set_option maxHeartbeats 900000
variable (p : Parameters)

theorem inf_right (hx : Dense (range p.x)) (r : Bits)
    (hv : ∀ j, p.family.tests.V r j = p.T r (p.x j)) (x : ℝ) :
    sInf (p.family.tests.V r '' {j | x < p.x j}) = p.T r x := by
  have hs (y : ℝ) (hy : x < y) : ∃ j, x < p.x j ∧ p.x j < y := by
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := hx.exists_between hy
    exact ⟨j,hj⟩
  obtain ⟨j,hj,_⟩ := hs (x+1) (by linarith)
  refine IsGLB.csInf_eq ?_ ⟨_,j,hj,rfl⟩
  constructor
  · rintro _ ⟨k,hk,rfl⟩
    rw [hv]
    exact (p.strict_decoded r).monotone (le_of_lt hk)
  intro b hb
  apply ge_of_tendsto (right_continuous p.Kpos (p.decoded_smooth r).1.continuous (p.signal_last r) x)
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨k,hk,hky⟩ := hs y hy
  exact (hb (show p.family.tests.V r k ∈ p.family.tests.V r '' {i | x < p.x i} from
    ⟨_,hk,rfl⟩)).trans ((hv k).le.trans ((p.strict_decoded r) hky).le)

theorem alternative_laws (hx : Dense (range p.x)) (e : Data) (hf : e.F = p.F) :
    ∃ r, Tendsto e.seq atTop (𝓝 r) ∧ p.cost (p.T r) (p.d r) = p.optimum ∧
      (∀ x, p.T r x-x = sInf (p.family.tests.V r '' {j | x < p.x j})-x) ∧
      (∀ y, p.d r y = y + deriv (P p.σ (profile r)) y / P p.σ (profile r) y) := by
  obtain ⟨r,ht,_,hu,ha,ho,_,hv,_⟩ := p.selected_solution e hf
  refine ⟨r,ht,ho,fun x => by rw [p.inf_right hx r hv x],?_⟩
  intro y
  let μ := p.source.map (p.T r)
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  have hd : DifferentiableAt ℝ (density μ) y := by
    rw [show density μ = fun z => unitFactor * Z μ z from funext (density_eq μ)]
    exact ((Zderiv μ y).const_mul _).differentiableAt
  rw [p.optimal_receiver ho, p.optimal_density hu]
  unfold obs
  rw [deriv_div_const,div_div_div_cancel_right₀ (density_pos μ 0).ne']
  exact score_normalized μ y

theorem proposal_limits (e : Data) (hf : e.F = p.F)
    {S h : ℝ → ℝ} (ha : Admissible p.source S h) {lo hi : ℕ → ℝ}
    (hl : Tendsto lo atTop (𝓝 (p.cost S h))) (hu : Tendsto hi atTop (𝓝 (p.cost S h))) :
    Tendsto (fun q => max (lo q-(e.z q+7*η q/2)) 0) atTop (𝓝 (p.cost S h-p.optimum)) ∧
    Tendsto (fun q => hi q-(e.z q-η q/2)) atTop (𝓝 (p.cost S h-p.optimum)) := by
  have he : Tendsto e.z atTop (𝓝 p.optimum) := by
    have h1 := (tendsto_const_nhds (x := p.optimum)).sub (eta_lim.div_const 2)
    have h2 := (tendsto_const_nhds (x := p.optimum)).add (eta_lim.div_const 2)
    rw [zero_div,sub_zero] at h1
    rw [zero_div,add_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
      (fun q => by linarith [(p.score_bounds e hf q).2])
      (fun q => by linarith [(p.score_bounds e hf q).1])
  have hv := (hl.sub (he.add ((eta_lim.const_mul 7).div_const 2))).max
    (tendsto_const_nhds (x := (0:ℝ)))
  have hw := hu.sub (he.sub (eta_lim.div_const 2))
  rw [mul_zero,zero_div,add_zero,max_eq_left (sub_nonneg.mpr (show p.optimum ≤ p.cost S h from cost_lower p.Kpos ha))] at hv
  rw [zero_div,sub_zero] at hw
  exact ⟨hv,hw⟩
end Wits.Gaussian.Parameters

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.EndpointLimits
public import Wits.Branch

@[expose] public section
/- Identify all four endpoint targets of Corollary 4.6.
   A left limit is represented by sup {T z | z < x}. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.Parameters
open Search
variable (p : Parameters)
set_option maxHeartbeats 1100000
def canonical : Set (ℝ → ℝ) :=
  {S | Admissible p.source S (p.fit S) ∧ p.cost S (p.fit S) = p.optimum ∧
       ∀ x, Tendsto S (𝓝[>] x) (𝓝 (S x))}
def optVals (x : ℝ) := {v | ∃ r, p.F r = p.optimum ∧ Opt (p.k^2) (R (p.d r)) x v}
def recVals (y : ℝ) := {v | ∃ r, p.F r = p.optimum ∧ v = p.d r y}

theorem in_canonical {r : Bits} (h : p.F r = p.optimum) :
    p.T r ∈ p.canonical ∧ p.fit (p.T r) = p.d r := by
  obtain ⟨ha,hu,hl⟩ := p.decoded r
  have ho := le_antisymm (hu.trans h.le) hl
  have he : p.fit (p.T r) = p.d r := (p.optimal_receiver ho).symm
  refine ⟨?_,he⟩
  unfold canonical
  simp only [mem_setOf,he]
  exact ⟨ha,ho,right_continuous p.Kpos (p.decoded_smooth r).1.continuous (p.signal_last r)⟩

theorem canonical_stream {S : ℝ → ℝ} (h : S ∈ p.canonical) :
    ∃ r, p.F r = p.optimum ∧ S = p.T r := by
  obtain ⟨ha,ho,hr⟩ := h
  obtain ⟨r,hf,he⟩ := p.exact_optimal_rep ha ho
  refine ⟨r,hf,?_⟩
  funext x
  apply tendsto_nhds_unique_of_frequently_eq (hr x)
    (right_continuous p.Kpos (p.decoded_smooth r).1.continuous (p.signal_last r) x)
  intro hbad
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hbad
  have hz : p.source (Ioo x u) = 0 := measure_mono_null hsub (ae_iff.mp he.1)
  have hz' := gaussianReal_absolutelyContinuous' 0 p.Vpos hz
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz'
  exact not_le_of_gt (sub_pos.mpr (show x < u from hu)) hz'

theorem point_nonempty (x y : ℝ) : (p.optVals x).Nonempty ∧ (p.recVals y).Nonempty := by
  obtain ⟨r,hr,_⟩ := p.optimum_attained
  exact ⟨⟨_,r,hr,(p.signal_last r x).1⟩,⟨_,r,hr,rfl⟩⟩

theorem left_endpoint (x : ℝ) :
    sInf (p.optVals x) = sInf ((fun S => sSup (S '' Iio x)) '' p.canonical) := by
  have h (r : Bits) := least_trace p.Kpos (p.decoded_smooth r).1.continuous
    (T := p.T r) (fun z => (p.signal_last r z).1) x
  apply csInf_eq_csInf_of_forall_exists_le
  · rintro v ⟨r,hr,hv⟩
    exact ⟨_,⟨_,(p.in_canonical hr).1,rfl⟩,(h r).2 v hv⟩
  rintro _ ⟨S,hS,rfl⟩
  obtain ⟨r,hr,rfl⟩ := p.canonical_stream hS
  exact ⟨_,⟨r,hr,(h r).1⟩,le_rfl⟩

theorem right_endpoint (x : ℝ) :
    sSup (p.optVals x) = sSup ((fun S => S x) '' p.canonical) := by
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro v ⟨r,hr,hv⟩
    exact ⟨_,⟨_,(p.in_canonical hr).1,rfl⟩,(p.signal_last r x).2 v hv⟩
  rintro _ ⟨S,hS,rfl⟩
  obtain ⟨r,hr,rfl⟩ := p.canonical_stream hS
  exact ⟨_,⟨r,hr,(p.signal_last r x).1⟩,le_rfl⟩

theorem receiver_endpoints (y : ℝ) :
    p.recVals y = (fun S => p.fit S y) '' p.canonical := by
  ext v
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨_,(p.in_canonical hr).1,congrFun (p.in_canonical hr).2 y⟩
  rintro ⟨S,hS,rfl⟩
  obtain ⟨r,hr,rfl⟩ := p.canonical_stream hS
  exact ⟨r,hr,congrFun (p.in_canonical hr).2 y⟩
end Wits.Gaussian.Parameters

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainInverse
public import Wits.GridPolicy

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
open Ramp
variable {p : Parameters} {T : ℝ → ℝ} {L : ℝ}

theorem ramp_deriv (ht : T ∈ p.canonical) (hl : 2 < L)
    {x : ℝ} (hx : T x < S T L x) : HasDerivAt (S T L) L x := by
  have h := target ht
  obtain ⟨y,hy,hline⟩ := h.linear_right hl hx
  have he : S T L =ᶠ[𝓝 x] (fun z => S T L x + L*(z-x)) := by
    filter_upwards [(ramp_cont ht hl).continuousAt.eventually (lt_mem_nhds hx),
      gt_mem_nhds hy] with z hz hz'
    rcases le_total x z with hab|hab
    · exact hline z ⟨hab,le_of_lt hz'⟩
    linarith only [h.linear hl hab hz]
  have hd : HasDerivAt (fun z => S T L x + L*(z-x)) L x := by
    simpa using (((hasDerivAt_id' x).sub_const x).const_mul L).const_add (S T L x)
  exact hd.congr_of_eventuallyEq he

def charge (p : Parameters) (T : ℝ → ℝ) (x v : ℝ) :=
  dens p x*(row (p.k^2) (R (p.fit T)) x v - Remote.score p T (p.fit T) x)

theorem charge_cont (ht : T ∈ p.canonical) :
    Continuous (fun z : ℝ × ℝ => charge p T z.1 z.2) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hr : Continuous (R (p.fit T)) := posterior_risk_cont (signal_moment p.source_moment.1 ht.1).2.1
  have hf := Remote.score_cont (Remote.canonical_policy ht)
  have hd : Continuous (dens p) := by unfold dens gaussianPDFReal;fun_prop
  unfold charge row
  fun_prop

theorem charge_nn (ht : T ∈ p.canonical) (x v : ℝ) : 0 ≤ charge p T x v :=
  mul_nonneg (gaussianPDFReal_nonneg ..) (sub_nonneg.mpr ((Remote.canonical_policy ht).opt x v))

theorem charge_eq (ht : T ∈ p.canonical) (x v : ℝ) :
    charge p T x v = dens p x*p.excess (p.fit T) x v := by
  have he : p.minimum (p.fit T) x = Remote.score p T (p.fit T) x := by
    apply IsLeast.csInf_eq
    exact ⟨mem_range_self (T x),by rintro _ ⟨u,rfl⟩;exact (Remote.canonical_policy ht).opt x _⟩
  rw [excess,he];rfl

theorem ramp_admissible (ht : T ∈ p.canonical) (hl : 2 < L) :
    Admissible p.source (S T L) (p.fit T) :=
  p.growth_admissible (ramp_cont ht hl).measurable ht.1.recv
    (by have := p.hs;positivity : 0 ≤ 2*p.σ) ((target ht).envelope hl) (Remote.canonical_policy ht).recv

theorem charge_cost (ht : T ∈ p.canonical) {U : ℝ → ℝ} (hu : Admissible p.source U (p.fit T)) :
    (∫ x, charge p T x (U x)) = p.cost U (p.fit T)-p.optimum := by
  have hi := row_int hu (p.k^2)
  have hi' := row_int ht.1 (p.k^2)
  have he := (to_density (p := p) (hi.sub hi')).2
  simp only [Pi.sub_apply] at he
  rw [integral_sub hi hi',← J_row hu,← J_row ht.1] at he
  rw [← ht.2.1]
  exact he

theorem substitution (ht : T ∈ p.canonical) (hl : 2 < L) :
    L*(p.cost (S T L) (p.fit T)-p.optimum) = ∫ v, charge p T (inv T L v) v := by
  let A := {x | T x < S T L x}
  have hm : MeasurableSet A := measurableSet_lt ht.1.sig (ramp_cont ht hl).measurable
  let f := fun v => charge p T (inv T L v) v
  have hn (x) (hx : x ∉ A) : charge p T x (S T L x) = 0 := by
    have hh : S T L x = T x := le_antisymm (le_of_not_gt hx) ((target ht).base hl x)
    simp [hh,charge,Remote.score]
  have hn' (v) (hv : v ∉ (S T L) '' A) : f v = 0 := by
    have h0 : inv T L v ∉ A := fun hh => hv ⟨_,hh,right_inv ht hl v⟩
    simpa only [right_inv ht hl] using hn _ h0
  have hd : ∀ x ∈ A, HasDerivWithinAt (S T L) ((fun _ => L) x) A x :=
    fun _ hx => (ramp_deriv ht hl hx).hasDerivWithinAt
  have he := integral_image_eq_integral_abs_deriv_smul hm hd ((target ht).strict hl).injective.injOn f
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hn'] at he
  simp only [abs_of_pos (by linarith : 0 < L),smul_eq_mul,f,left_inv ht hl] at he
  rw [← charge_cost ht (ramp_admissible ht hl),he,integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero hn]

end Wits.Gaussian.Gain

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainAttainment

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
variable {p : Parameters} {U H : ℕ → ℝ → ℝ} {L : ℕ → ℝ} {V T : ℝ → ℝ}

def Bstar (p : Parameters) := sInf (coeff p '' p.canonical)

theorem inf_eq (ht : minimal p T) : Bstar p = coeff p T := by
  unfold Bstar
  apply IsLeast.csInf_eq
  refine ⟨mem_image_of_mem _ ht.1,?_⟩
  rintro _ ⟨W,hw,rfl⟩
  exact ht.2 W hw

theorem sharp (p : Parameters) :
    Tendsto (fun L => L*(best p L-p.optimum)) atTop (𝓝 (Bstar p)) ∧
    (∃ T ∈ p.canonical, coeff p T = Bstar p) ∧
    (0 < Bstar p ↔ ∀ T ∈ p.canonical, (jumps T).Nonempty) := by
  obtain ⟨T,hT⟩ := attained p
  rw [inf_eq hT]
  exact ⟨sharp_rate hT,⟨T,hT.1,rfl⟩,fun hp V hv =>
    (coeff_positive hv).mp (hp.trans_le (hT.2 V hv)),fun hj =>
    (coeff_positive hT.1).mpr (hj _ hT.1)⟩

theorem selection
    (ha : ∀ n, Admissible p.source (U n) (H n)) (hg : ∀ n, gain (L n) (U n))
    (hl : ∀ n, 0 ≤ L n) (hl' : Tendsto L atTop atTop)
    (he : Tendsto (fun n => L n*(p.cost (U n) (H n)-best p (L n))) atTop (𝓝 0))
    (hv : MemLp V 2 p.source)
    (hs : Tendsto (fun n => ∫ x, (U n x - V x)^2 ∂p.source) atTop (𝓝 0)) :
    ∃ T ∈ p.canonical, V =ᵐ[p.source] T ∧ coeff p T = Bstar p := by
  have hu : ∀ T ∈ p.canonical, ∀ b > coeff p T, ∀ᶠ n in atTop,
      L n*(p.cost (U n) (H n)-p.optimum) < b := by
    intro T ht b hb
    obtain ⟨c,hc,hc'⟩ := exists_between hb
    filter_upwards [hl'.eventually (upper ht hc),he.eventually_lt_const (sub_pos.mpr hc')]
      with n h1 h2
    unfold scaled at h1
    linarith only [h1,h2]
  obtain ⟨k,T,hk,ht,hT,_⟩ := select_minimum ha hg hl hl' hu
  refine ⟨T,ht.1,?_,(inf_eq ht).symm⟩
  have hi (n) : Integrable (fun x => (U (k n) x - V x)^2) p.source := by
    have hf : MemLp (U (k n)) 2 p.source :=
      (memLp_two_iff_integrable_sq (ha _).sig.aestronglyMeasurable).mpr
        (signal_moment p.source_moment.1 (ha _)).1
    exact (memLp_two_iff_integrable_sq (hf.sub hv).aestronglyMeasurable).mp (hf.sub hv)
  obtain ⟨i,hi',hh⟩ := loss_subseq hi (fun _ _ => sq_nonneg _) (hs.comp hk.tendsto_atTop)
  filter_upwards [hT,hh] with x hx hx'
  have h0 := tendsto_nhds_unique (((hx.comp hi'.tendsto_atTop).sub_const (V x)).pow 2) hx'
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h0)).symm

theorem rectangle_positive (hk : p.k ≤ 0.21) (hs : 4.99 ≤ p.σ) : 0 < Bstar p := by
  apply (sharp p).2.2.mpr
  intro W hw
  obtain ⟨_,⟨x,_,hx⟩,_⟩ := (Remote.theorem_3_2 hk hs hw).exists
  exact ⟨x,sub_pos.mp ((show 0 ≤ (1.075:ℝ)/p.σ^2*|x| by positivity).trans_lt hx)⟩

end Wits.Gaussian.Gain

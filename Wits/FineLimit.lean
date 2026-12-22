/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineAttained
public import Wits.ResolutionRates

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {U H : ℕ → ℝ → ℝ} {L : ℕ → ℕ} {V : ℝ → ℝ}

def Astar (p : Parameters) := sInf (A p '' p.canonical)
theorem inf_eq (ht : minimal p T) : Astar p = A p T := by
  unfold Astar
  apply IsLeast.csInf_eq
  refine ⟨mem_image_of_mem _ ht.1,?_⟩
  rintro _ ⟨W,hw,rfl⟩
  exact ht.2 W hw

theorem eq_a (p : Parameters) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(p.JN n-p.optimum)) atTop (𝓝 (Astar p)) ∧
    (∃ T ∈ p.canonical, A p T = Astar p) ∧ 0 < Astar p := by
  obtain ⟨T,hT⟩ := attained p
  rw [inf_eq hT]
  have hp := mass_positive hT.1
  have hk := p.Kpos
  exact ⟨sharp_rate hT,⟨T,hT.1,rfl⟩,by unfold A; positivity⟩

theorem selection (ha : ∀ n, Admissible p.source (U n) (H n)) (hg : ∀ n, levels (L n) (U n))
    (hl : Tendsto L atTop atTop)
    (he : Tendsto (fun n => (L n:ℝ)^2*(p.cost (U n) (H n)-p.JN (L n))) atTop (𝓝 0))
    (hv : MemLp V 2 p.source)
    (hs : Tendsto (fun n => ∫ x, (U n x - V x)^2 ∂p.source) atTop (𝓝 0)) :
    ∃ T ∈ p.canonical, V =ᵐ[p.source] T ∧ A p T = Astar p := by
  have hu : ∀ T ∈ p.canonical, ∀ b > A p T, ∀ᶠ n in atTop, priced p L U H n < b := by
    intro T ht b hb
    obtain ⟨c,hc,hc'⟩ := exists_between hb
    filter_upwards [hl.eventually (upper ht hc),he.eventually_lt_const (sub_pos.mpr hc')]
      with n h1 h2
    unfold scaled at h1
    unfold priced
    linarith only [h1,h2]
  obtain ⟨k,T,hk,ht,hT,_⟩ := take_limit ha hg hl hu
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

end Wits.Gaussian.Fine

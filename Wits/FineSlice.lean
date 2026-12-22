/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FinePart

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
variable {I : Set ℝ} {c M q : ℝ}

def paid (p : Parameters) (T S : ℝ → ℝ) (N : ℕ) (I : Set ℝ) :=
  12/p.k^2*(N:ℝ)^2*(∫ x in I, Gain.charge p T x (S x))
def used (p : Parameters) (T : ℝ → ℝ) (j : ℕ) (I : Set ℝ) :=
  ∫ x in core T j ∩ I, mass p T x

theorem slice_scaled (ht : T ∈ p.canonical) (j : ℕ) (ha : α < 1) (hi : MeasurableSet I)
    (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ S, Measurable S → levels N S →
      3*c^2*(α*used p T j I) ≤ paid p T S N I + 2*c^3*share N S I := by
  obtain ⟨r,hr,rfl⟩ := p.canonical_stream ht
  have h : Tendsto (fun N : ℕ => c/(2*(N:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0:ℝ)<2))
  filter_upwards [h.eventually (slice_floor ht (p.in_canonical hr).2 (core_compact _ j)
    (core_clear _ j) ha hi),eventually_gt_atTop 0] with n hh hn
  intro S hs hl
  have hf := image_finite hl univ
  rw [image_univ] at hf
  have hN : 0 < (n:ℝ) := by positivity
  have hk := p.Kpos
  have hu := hh (by positivity) S hs hf
  unfold used paid share
  have hk0 := p.hk
  convert mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 12/p.k^2*(n:ℝ)^2) using 1 <;> field_simp <;> ring

theorem paid_total (ht : T ∈ p.canonical) (hs : Admissible p.source S (p.fit T))
    (hl : levels N S) (hi : MeasurableSet I) :
    paid p T S N I + paid p T S N Iᶜ = 12/p.k^2*((N:ℝ)^2*(p.cost S (p.fit T)-p.optimum)) := by
  have hf := image_finite hl univ
  rw [image_univ] at hf
  unfold paid
  rw [← mul_add,integral_add_compl hi (charge_integrable ht hs.sig hf),Gain.charge_cost ht hs]
  ring

theorem used_limit (ht : T ∈ p.canonical) (hi : MeasurableSet I) :
    Tendsto (fun j => used p T j I) atTop (𝓝 (∫ x in I, mass p T x)) := by
  have hm : ∀ᵐ x ∂volume.restrict I, x ∈ clear T := ae_restrict_of_ae (clear_ae ht)
  unfold used
  simp_rw [← Measure.restrict_restrict' hi,← integral_indicator
    (core_compact T _).measurableSet]
  have h := (mass_integrable ht).integrableOn (s := I)
  apply tendsto_integral_filter_of_dominated_convergence (mass p T)
    (.of_forall fun n => (h.indicator (core_compact T n).measurableSet).aestronglyMeasurable) _ h
  · filter_upwards [hm] with x hx
    rw [← core_union] at hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono
      (fun m hm => (indicator_of_mem (core_inc T hm hn) _).symm))
  exact .of_forall fun n => .of_forall fun x => (norm_indicator_le_norm_self _ _).trans
    (by rw [Real.norm_eq_abs,abs_of_nonneg (mass_nn ht x)])

end Wits.Gaussian.Fine

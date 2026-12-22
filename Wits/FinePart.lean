/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineCounts

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {C d f W e : ℝ} {I J : Set ℝ} {M : ℕ}

theorem slice_floor (ht : p.T r ∈ p.canonical) (hr : p.fit (p.T r) = p.d r)
    (hc : IsCompact K) (hk : K ⊆ clear (p.T r)) (ha : α < 1) (hi : MeasurableSet I) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → ∀ S, Measurable S → (range S).Finite →
      p.k^2*t^2*(α*(∫ x in K ∩ I, mass p (p.T r) x)) ≤
      (∫ x in I, Gain.charge p (p.T r) x (S x)) + ((S '' I).ncard:ℝ)*(p.k^2*(4/3)*t^3) := by
  have h : Tendsto (fun t : ℝ => (r,t)) (𝓝 0) (𝓝 (r,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [h.eventually (cover_uniform ht hc hk ha)] with t hy
  intro ht0 S hs hf
  have hh : (S '' I).Finite := hf.subset (image_subset_range _ _)
  let A := hh.toFinset
  choose w hw hw' using hy
  obtain ⟨hi',he'⟩ := extra_total p r A ht0 hw
  have hj := charge_integrable ht hs hf
  have hn' (x) : 0 ≤ ∑ v ∈ A, extra p r t v (w v) x :=
    Finset.sum_nonneg fun v _ => extra_nn _ _ _ _ _ (hw v)
  have h1 : (∫ x in K ∩ I, weightCut p r α t x) ≤
      ∫ x in K ∩ I, Gain.charge p (p.T r) x (S x) + ∑ v ∈ A, extra p r t v (w v) x := by
    apply setIntegral_mono_on (((mass_integrable ht).const_mul α).const_mul _).integrableOn
      (hj.add hi').integrableOn (hc.measurableSet.inter hi)
    intro x hx
    apply (hw' (S x) x hx.1).trans
    have heq : dens p x*p.gap r x (S x) = Gain.charge p (p.T r) x (S x) := by
      unfold Gain.charge Remote.score
      rw [hr]
      rfl
    change dens p x*p.gap r x (S x) + extra p r t (S x) (w (S x)) x ≤ _
    rw [heq]
    have hmem : S x ∈ A := hh.mem_toFinset.mpr (mem_image_of_mem _ hx.2)
    exact add_le_add_right (Finset.single_le_sum
      (f := fun v => extra p r t v (w v) x)
      (fun v _ => extra_nn _ _ _ _ _ (hw v)) hmem) _
  simp only [weightCut,integral_const_mul] at h1
  rw [integral_add hj.integrableOn hi'.integrableOn] at h1
  apply h1.trans
  apply add_le_add
  · exact setIntegral_mono_set hj.integrableOn (.of_forall (fun x => Gain.charge_nn ht _ _))
      (.of_forall fun _ h => h.2)
  rw [ncard_eq_toFinset_card _ hh,← show A.card = hh.toFinset.card from rfl,← he']
  exact setIntegral_le_integral hi' (.of_forall hn')

end Wits.Gaussian.Fine

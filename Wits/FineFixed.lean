/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineSort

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

theorem construct_fixed (ht : T ∈ p.canonical) (hl : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n) :
    ∃ U : ℕ → ℝ → ℝ, (∀ n, Admissible p.source (U n) (p.fit T) ∧ levels (L n) (U n) ∧ Monotone (U n)) ∧
      Tendsto (fun n => (L n:ℝ)^2*(p.cost (U n) (p.fit T)-p.optimum)) atTop (𝓝 (A p T)) := by
  obtain ⟨r,hr,rfl⟩ := p.canonical_stream ht
  choose U ha hv hm hc using fun n => fixed_trial ht (hp n)
  refine ⟨U,fun n => ⟨ha n,hv n,hm n⟩,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    exact sharp_lower ht hl tendsto_const_nhds ha hv
      (fun _ => .inr (p.in_canonical hr).2.symm) hb
  intro b hb
  let w := ∫ x, mass p (p.T r) x
  have hd : Continuous (fun y : ℝ => p.k^2/12*y^3) := by fun_prop
  have h : ∀ᶠ y in 𝓝[>] w, p.k^2/12*y^3 < b :=
    hd.continuousWithinAt.eventually (gt_mem_nhds hb)
  have h' : ∀ᶠ y in 𝓝[>] w, w < y := self_mem_nhdsWithin
  obtain ⟨y,hy,hy'⟩ := (h.and h').exists
  filter_upwards [hl.eventually (nearly ht hy'),hl.eventually
    (eta_lim.eventually_lt_const (sub_pos.mpr hy))] with n hn hn'
  obtain ⟨V,hV,hg,hu⟩ := hn
  apply (hc n _ ⟨V,hV,hg,rfl⟩).trans
  linarith only [hu,hn']

end Wits.Gaussian.Fine

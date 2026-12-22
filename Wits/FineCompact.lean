/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineCenter

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}

theorem local_cap (ht : p.T r ∈ p.canonical) (hc : IsCompact K) (hk : K ⊆ clear (p.T r))
    (ha : α < 1) (v : ℝ) :
    ∀ᶠ y : Site in 𝓝 ((r,(0:ℝ)),v), ∃ B > 0, ∀ x ∈ K, dominatedAt p r α B y x := by
  have he : ∃ B > 0, ∀ x ∈ K, v = p.T r x →
      α*mass p (p.T r) x < B ∧ B < mass p (p.T r) x := by
    by_cases h : ∃ x ∈ K, v = p.T r x
    · obtain ⟨x,hx,rfl⟩ := h
      have hp := mass_pos p (hk hx)
      obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hp (mul_lt_of_lt_one_left hp ha))
      refine ⟨b,(max_lt_iff.mp hb).1,fun y _ hy => ?_⟩
      rw [← (Gain.target ht).inc.injective hy]
      exact ⟨(max_lt_iff.mp hb).2,hb'⟩
    exact ⟨1,one_pos,fun x hx h' => False.elim (h ⟨x,hx,h'⟩)⟩
  obtain ⟨b,hb,hh⟩ := he
  suffices hz : ∀ᶠ y : Site in 𝓝 ((r,(0:ℝ)),v), ∀ x ∈ K, dominatedAt p r α b y x from
    hz.mono fun _ h => ⟨b,hb,h⟩
  apply hc.eventually_forall_of_forall_eventually
  intro x hx
  by_cases ho : v = p.T r x
  · rw [ho]
    exact center_local (hk hx) hb (hh x hx ho).1 (hh x hx ho).2
  exact away_local (hk hx) hb ho ht

theorem gap_far (p : Parameters) (s : Bits) (hv : 2*|x|+(p.D+1) < |v|) :
    p.k^2 ≤ p.gap s x v := by
  have hd : 0 ≤ p.D := p.family.hd.le
  by_contra! hn
  have h1 : row (p.k^2) (R (p.d s)) x (p.T s x) ≤ p.k^2*(x^2+p.D^2) :=
    p.family.at_signal (profile s) x
  change row (p.k^2) (R (p.d s)) x v - row (p.k^2) (R (p.d s)) x (p.T s x) < p.k^2 at hn
  have h2 : row (p.k^2) (R (p.d s)) x v ≤ p.k^2*(x^2+(p.D+1)^2) := by
    linarith [mul_nonneg p.Kpos.le hd]
  exact (not_le.mpr hv) (growth p.Kpos (R_nn ..) (by linarith) h2)

theorem cover_uniform (ht : p.T r ∈ p.canonical) (hc : IsCompact K)
    (hk : K ⊆ clear (p.T r)) (ha : α < 1) :
    ∀ᶠ y : Bits × ℝ in 𝓝 (r,0), ∀ v, ∃ B > 0, ∀ x ∈ K, dominatedAt p r α B (y,v) x := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (continuous_id (X := ℝ)).continuousOn
  let L := 2*M+(p.D+1)
  have h1 : ∀ᶠ y : Bits × ℝ in 𝓝 (r,0), ∀ v ∈ Icc (-L) L,
      ∃ B > 0, ∀ x ∈ K, dominatedAt p r α B (y,v) x :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun v _ => local_cap ht hc hk ha v)
  have h2 : ∀ᶠ y : Bits × ℝ in 𝓝 (r,0), ∀ x ∈ K,
      weightCut p r α y.2 x ≤ dens p x*p.k^2 := by
    apply hc.eventually_forall_of_forall_eventually
    intro x hx
    have he : Tendsto (fun z : (Bits × ℝ) × ℝ => ((z.1,(0:ℝ)),z.2))
        (𝓝 ((r,0),x)) (𝓝 (((r,0),0),x)) := by
      exact ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).tendsto _
    have hg := (cut_local p r α 0 (hk hx)).comp he
    have hf := ((d_cont p).comp continuous_snd).tendsto ((r,(0:ℝ)),x)
    exact (hg.eventually_lt (hf.mul_const (p.k^2)) (mul_pos (d_pos p x) p.Kpos)).mono fun _ h => h.le
  filter_upwards [h1,h2] with y hl hh
  intro v
  rcases le_or_gt |v| L with hv|hv
  · exact hl v (abs_le.mp hv)
  refine ⟨1,one_pos,fun x hx => ?_⟩
  have hx' : |x| ≤ M := by simpa using hM x hx
  have h := gap_far p y.1 (v := v) (x := x) (by unfold L at hv;linarith)
  exact (hh x hx).trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h (d_pos ..).le)
    (extra_nn _ _ _ _ _ one_pos))

end Wits.Gaussian.Fine

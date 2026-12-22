/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14OuterCut

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 250000
open Parameters

open Fine Central Search
variable {p : Parameters} {r s : Bits} {x u v A α : ℝ} {K : Set ℝ}

theorem outside_bound (p : Parameters) (s : Bits) (x : ℝ)
    (hu : Opt (p.k^2) (R (p.d s)) x u) :
    |u| ≤ 2*|x| + (p.D+1) := by
  by_contra! h
  have he := gap_far p s h
  change p.k^2 ≤ row (p.k^2) (R (p.d s)) x u - row (p.k^2) (R (p.d s)) x (p.T s x) at he
  exact (not_le.mpr p.Kpos) (he.trans (sub_nonpos.mpr (hu _)))

theorem uniform_cut (ht : p.T r ∈ p.canonical) (hc : IsCompact K)
    (hk : K ⊆ clear (p.T r)) (h0 : 0 ≤ A)
    (hA : ∀ x ∈ K, A < p.k^2*dens p x/deriv (p.T r) x) :
    ∀ᶠ y : Bits × ℝ in 𝓝 (r,0), ∀ x ∈ K, ∀ u v : ℝ, supportsCut p A (y,x,u,v) := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (continuous_id (X := ℝ)).continuousOn
  let L := 2*M+(p.D+1)
  let B := Icc (-L) L
  have hb : IsCompact B := isCompact_Icc
  have h1 : ∀ᶠ y : Bits × ℝ in 𝓝 (r,0),
      ∀ w ∈ K ×ˢ B ×ˢ B, supportsCut p A (y,w) := by
    apply (hc.prod (hb.prod hb)).eventually_forall_of_forall_eventually
    intro w hw
    exact point_cut ht (hk hw.1) (hA _ hw.1) h0 _ _
  have h2 : ∀ᶠ y : Bits × ℝ in 𝓝 (r,0), ∀ x ∈ K, A*y.2^2 ≤ dens p x * p.k^2 := by
    apply hc.eventually_forall_of_forall_eventually
    intro x _
    have hf : Continuous (fun z : (Bits × ℝ) × ℝ => A*z.1.2^2) := by fun_prop
    have hg : Continuous (fun z : (Bits × ℝ) × ℝ => dens p z.2*p.k^2) :=
      ((d_cont p).comp continuous_snd).mul continuous_const
    have he : A*(0:ℝ)^2 < dens p x*p.k^2 := by
      rw [zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact mul_pos (d_pos p x) p.Kpos
    exact ((hf.tendsto ((r,0),x)).eventually_lt (hg.tendsto _) he).mono (fun _ h => h.le)
  filter_upwards [h1,h2] with y hl hh
  intro x hx u v hu
  have hx' : |x| ≤ M := by simpa using hM x hx
  rcases le_or_gt |v| L with hv|hv
  · have hu' : u ∈ B := abs_le.mp ((outside_bound p y.1 x hu).trans (by unfold L;linarith))
    exact hl (x,u,v) ⟨hx,hu',abs_le.mp hv⟩ hu
  have h := gap_far p y.1 (v := v) (x := x) (by unfold L at hv;linarith)
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) h0).trans
    ((hh x hx).trans (mul_le_mul_of_nonneg_left h (d_pos ..).le))

theorem choose_radius {X : Type} [TopologicalSpace X] {a : X}
    (P : X × ℝ → Prop) (hh : ∀ᶠ y in 𝓝 (a,0), P y) :
    ∃ γ > (0:ℝ), ∀ᶠ s in 𝓝 a, P (s,γ) := by
  rw [nhds_prod_eq] at hh
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp hh
  have hq' : ∀ᶠ γ in 𝓝[>] (0:ℝ), q γ := hq.filter_mono nhdsWithin_le_nhds
  obtain ⟨γ,hγ,hg⟩ := (hq'.and self_mem_nhdsWithin).exists
  exact ⟨γ,hg,hp.mono (fun _ hs => h hs hγ)⟩

theorem common_radius (ht : p.T r ∈ p.canonical) (hc : IsCompact K)
    (hk : K ⊆ clear (p.T r)) (h0 : 0 ≤ A)
    (hA : ∀ x ∈ K, A < p.k^2*dens p x/deriv (p.T r) x) :
    ∃ γ > (0:ℝ), ∀ᶠ s in 𝓝 r, ∀ x ∈ K, ∀ u v : ℝ,
      Opt (p.k^2) (R (p.d s)) x u →
      A*min ((v-u)^2) (γ^2) ≤ dens p x * p.gap s x v := by
  obtain ⟨γ,hγ,h⟩ := choose_radius (a := r)
    (fun y => ∀ x ∈ K, ∀ u v : ℝ, supportsCut p A (y,x,u,v))
    (uniform_cut ht hc hk h0 hA)
  refine ⟨γ,hγ,?_⟩
  filter_upwards [h] with s hs
  intro x hx u v hu
  exact hs x hx u v hu

end Wits.Gaussian.V14

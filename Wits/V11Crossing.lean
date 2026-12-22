/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Switch
public import Wits.CanonicalPoints

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

theorem canonical_data (t : T ∈ p.canonical) :
    (∀ v, AnalyticAt ℝ (R (p.fit T)) v) ∧
      (∀ x, Last (p.k^2) (R (p.fit T)) x (T x)) ∧ StrictMono T := by
  obtain ⟨r,hr,rfl⟩ := p.canonical_stream t
  rw [(p.in_canonical hr).2]
  exact ⟨risk_analytic (trial_cont _ _) (by have := p.hs; positivity)
    (trial_bound p.hs (profile r)), p.signal_last r,p.strict_decoded r⟩

theorem corollary_S15_3 (t : T ∈ p.canonical) (jump : sSup (T '' Iio c) < T c)
    (i : Convex ℝ I) (o : IsOpen I) (hc : c ∈ I)
    (l : AnalyticOnNhd ℝ L I) (u : AnalyticOnNhd ℝ U I)
    (hl : L =ᶠ[𝓝[<] c] T) (hu : U =ᶠ[𝓝[>] c] T) :
    let D := fun x => row (p.k^2) (R (p.fit T)) x (U x) - row (p.k^2) (R (p.fit T)) x (L x)
    StrictAntiOn D I ∧ (∀ x ∈ I, D x = 0 ↔ x = c) ∧
      ∀ x ∈ I, HasDerivAt D (-2*p.k^2*(U x-L x)) x := by
  obtain ⟨q,tl,st⟩ := canonical_data t
  have lt : Tendsto T (𝓝[<] c) (𝓝 (sSup (T '' Iio c))) := st.monotone.tendsto_nhdsLT c
  have wl : L c = sSup (T '' Iio c) :=
    tendsto_nhds_unique ((l c hc).continuousAt.continuousWithinAt) (lt.congr' hl.symm)
  have wu : U c = T c :=
    tendsto_nhds_unique ((u c hc).continuousAt.continuousWithinAt) ((t.2.2 c).congr' hu.symm)
  have el := continued_inverse p.Kpos q i hc l
    ((hl.frequently.mono fun x e => show Opt (p.k^2) (R (p.fit T)) x (L x) by rw [e];exact (tl x).1).filter_mono
      (nhdsWithin_mono c fun _ hx => ne_of_lt hx))
  have eu := continued_inverse p.Kpos q i hc u
    ((hu.frequently.mono fun x e => show Opt (p.k^2) (R (p.fit T)) x (U x) by rw [e];exact (tl x).1).filter_mono
      (nhdsWithin_mono c fun _ hx => ne_of_gt hx))
  obtain ⟨z,_,sep⟩ := separate_continuations (analytic_state (p.k^2) q) i o hc l u el eu
    (by rw [wl,wu];exact jump)
  let D := fun x => row (p.k^2) (R (p.fit T)) x (U x) - row (p.k^2) (R (p.fit T)) x (L x)
  have hd (x : ℝ) (hx : x ∈ I) : HasDerivAt D (-2*p.k^2*(U x-L x)) x := by
    convert (branch_cost_derivative p.Kpos q (u x hx) (eu hx)).sub
      (branch_cost_derivative p.Kpos q (l x hx) (el hx)) using 1
    ring
  have hanti : StrictAntiOn D I := by
    apply strictAntiOn_of_deriv_neg i (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    intro x hx
    have hy := interior_subset hx
    rw [(hd x hy).deriv]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) p.Kpos)
      (sub_pos.mpr ((sep x hy).1.trans (sep x hy).2))
  have h0 : D c = 0 := by
    have cq : Continuous (R (p.fit T)) := continuous_iff_continuousAt.mpr fun x => (q x).continuousAt
    have ht := (least_trace p.Kpos cq (T := T) (fun y => (tl y).1) c).1
    dsimp [D]
    rw [wu,wl]
    exact sub_eq_zero.mpr (le_antisymm ((tl c).1 _) (ht _))
  exact ⟨hanti,fun x hx => ⟨fun h => hanti.injOn hx hc (h.trans h0.symm),fun h => h.symm ▸ h0⟩,hd⟩

end Wits.Gaussian.V11

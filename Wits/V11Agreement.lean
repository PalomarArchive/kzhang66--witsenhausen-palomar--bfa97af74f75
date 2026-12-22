/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Crossing

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

theorem state_coincidence (f : ∀ x, AnalyticAt ℝ F x) (g' : ∀ x, AnalyticAt ℝ g x)
    (hf : ∀ x, F (T x) = x) (hg : ∀ x, g (U x) = x) (hm : Monotone T)
    (hs : {x ∈ Icc a b | T x = U x}.Infinite) : F = g := by
  let E := {x ∈ Icc a b | T x = U x}
  have hi : (T '' E).Infinite := hs.image (Function.LeftInverse.injective hf).injOn
  have he : T '' E ⊆ Icc (T a) (T b) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hm hx.1.1,hm hx.1.2⟩
  obtain ⟨z,_,hz⟩ := hi.exists_accPt_of_subset_isCompact isCompact_Icc he
  have h : ∃ᶠ v in 𝓝[≠] z, F v = g v := by
    intro hn
    obtain ⟨v,⟨hv,x,hx,rfl⟩,ne⟩ := (accPt_iff_frequently.mp hz |>.and_eventually
      (eventually_nhdsWithin_iff.mp hn)).exists
    apply ne hv
    exact (hf x).trans ((congrArg g hx.2).trans (hg x)).symm
  have ff : AnalyticOnNhd ℝ F univ := fun x _ => f x
  funext x
  exact ff.eqOn_of_preconnected_of_frequently_eq (fun y _ => g' y)
    isPreconnected_univ (mem_univ z) h (mem_univ x)

theorem last_from_common_inverse (hk : 0 < K) (q : ∀ v, AnalyticAt ℝ Q v)
    (h' : ∀ v, AnalyticAt ℝ h v) (he : inverseState K Q = inverseState K h)
    (t : Last K Q x a) (u : Last K h x b) : a = b := by
  have hd (v : ℝ) : HasDerivAt (fun z => Q z-h z) 0 v := by
    have eq : deriv Q v = deriv h v := by
      have h1 := congrFun he v
      unfold inverseState at h1
      exact mul_left_cancel₀ (inv_ne_zero (by positivity : 2*K ≠ 0)) (add_left_cancel h1)
    simpa only [eq,sub_self] using!
      ((q v).differentiableAt.hasDerivAt.sub (h' v).differentiableAt.hasDerivAt)
  have diff (v w : ℝ) := is_const_of_deriv_eq_zero
    (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) v w
  apply le_antisymm
  · apply u.2
    intro w
    have ht := t.1 w
    unfold row at *
    linarith [diff a w]
  · apply t.2
    intro w
    have hu := u.1 w
    unfold row at *
    linarith [diff b w]

theorem theorem_S19_1_agreement (ht : T ∈ p.canonical) (hu : U ∈ p.canonical) (hne : T ≠ U)
    (a b : ℝ) : {x ∈ Icc a b | T x = U x}.Finite := by
  obtain ⟨q,t,st⟩ := canonical_data ht
  obtain ⟨r,u,_⟩ := canonical_data hu
  by_contra hin
  have he := state_coincidence (analytic_state (p.k^2) q) (analytic_state (p.k^2) r)
    (fun x => inverse_state p.Kpos q (t x).1) (fun x => inverse_state p.Kpos r (u x).1)
    st.monotone hin
  exact hne (funext fun x => last_from_common_inverse p.Kpos q r he (t x) (u x))

end Wits.Gaussian.V11

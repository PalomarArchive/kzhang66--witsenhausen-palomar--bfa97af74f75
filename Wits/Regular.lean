/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Conjugate
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Dual
set_option maxHeartbeats 820000
variable {T F : ℝ → ℝ}

theorem analytic_inverse {x : ℝ} (ha : AnalyticAt ℝ F (T x))
    (hn : deriv F (T x) ≠ 0) (ht : ContinuousAt T x) (hin : ∀ y, F (T y) = y)
    (hm : Monotone T) : AnalyticAt ℝ T x ∧ 0 < deriv T x := by
  have h := (ha.contDiffAt (n := 1)).hasStrictDerivAt_deriv one_ne_zero
  have hd := h.hasStrictFDerivAt_equiv hn
  let p := hd.toOpenPartialHomeomorph F
  have hs : T x ∈ p.source := hd.mem_toOpenPartialHomeomorph_source
  have hp : AnalyticAt ℝ p.symm (F (T x)) :=
    p.analyticAt_symm' hs ha hd.hasFDerivAt.fderiv
  rw [hin] at hp
  have he : (p.symm : ℝ → ℝ) =ᶠ[𝓝 x] T := by
    filter_upwards [ht (p.open_source.mem_nhds hs)] with y hy
    have hy' : p.symm (F (T y)) = T y := p.left_inv hy
    rwa [hin] at hy'
  have hu := h.hasDerivAt.of_local_left_inverse ht hn (.of_forall hin)
  have hl : 0 ≤ (deriv F (T x))⁻¹ := by
    have hv := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (by simp)).mp hu.hasDerivWithinAt
    apply ge_of_tendsto hv
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hm (le_of_lt hy))) (sub_nonneg.mpr (le_of_lt hy))
  exact ⟨hp.congr he,hu.deriv.symm ▸ lt_of_le_of_ne hl (Ne.symm (inv_ne_zero hn))⟩

theorem finite_critical (ha : ∀ x, AnalyticAt ℝ F x) (hin : ∀ x, F (T x) = x)
    (a b : ℝ) : {z ∈ Icc a b | deriv F z = 0}.Finite := by
  by_contra h
  obtain ⟨x,_,hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h isCompact_Icc
    (fun _ hz => hz.1)
  have hf : ∃ᶠ z in 𝓝[≠] x, deriv F z = 0 := by
    intro hbad
    obtain ⟨z,hz,h0⟩ := (accPt_iff_frequently.mp hx |>.and_eventually
      (eventually_nhdsWithin_iff.mp hbad)).exists
    exact h0 hz.1 hz.2.2
  have hd : AnalyticOnNhd ℝ (deriv F) univ := fun y _ => (ha y).deriv
  have he := hd.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ x) hf
  have hu := is_const_of_deriv_eq_zero (fun y => (ha y).differentiableAt)
    (fun y => he (mem_univ y)) (T 0) (T 1)
  rw [hin,hin] at hu
  exact zero_ne_one hu

theorem finite_bad (ha : ∀ x, AnalyticAt ℝ F x) (hin : ∀ x, F (T x) = x)
    (hm : Monotone T) (hr : ∀ x, Tendsto T (𝓝[>] x) (𝓝 (T x)))
    (hl : ∀ x, F (sSup (T '' Iio x)) = x) (a b : ℝ) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ x ∈ Icc a b, x ∉ E → AnalyticAt ℝ T x ∧ 0 < deriv T x := by
  let L := fun x => sSup (T '' Iio x)
  let D := {z ∈ Icc (T (a-1)) (T b) | deriv F z = 0}
  have hd : D.Finite := finite_critical ha hin _ _
  let jumps := {x ∈ Icc a b | L x < T x}
  have hL (x : ℝ) : L x ≤ T x := csSup_le (nonempty_Iio.image _)
    (by rintro _ ⟨y,hy,rfl⟩;exact hm (le_of_lt hy))
  have hgap {x y : ℝ} (h : x < y) : T x ≤ L y :=
    le_csSup (hm.map_bddAbove bddAbove_Iio) ⟨x,h,rfl⟩
  have hf : jumps.Finite := by
    have hb : ∀ x ∈ jumps, ∃ v ∈ D, L x < v ∧ v < T x := by
      intro x hx
      have hc : Continuous F := continuous_iff_continuousAt.mpr fun _ => (ha _).continuousAt
      obtain ⟨v,hv,hv'⟩ := exists_deriv_eq_zero hx.2 hc.continuousOn ((hl x).trans (hin x).symm)
      exact ⟨v,⟨⟨(hgap (show a-1<x by linarith [hx.1.1])).trans hv.1.le,
        hv.2.le.trans (hm hx.1.2)⟩,hv'⟩,hv⟩
    choose! g hg hv using hb
    have hi : InjOn g jumps := by
      intro x hx y hy he
      rcases lt_trichotomy x y with h|h|h
      · linarith [(hv x hx).2,(hv y hy).1,hgap h]
      · exact h
      · linarith [(hv y hy).2,(hv x hx).1,hgap h]
    exact (hd.subset (show g '' jumps ⊆ D by rintro _ ⟨x,hx,rfl⟩;exact hg x hx)).of_finite_image hi
  refine ⟨jumps ∪ F '' D,hf.union (hd.image F),?_⟩
  intro x hx hx'
  have he : L x = T x := le_antisymm (hL x) (not_lt.mp fun h => hx' (Or.inl ⟨hx,h⟩))
  have hc : ContinuousAt T x := by
    have h1 : Tendsto T (𝓝[<] x) (𝓝 (L x)) := hm.tendsto_nhdsLT x
    rw [he] at h1
    exact continuousAt_iff_continuous_left_right.mpr
      ⟨continuousWithinAt_Iio_iff_Iic.mp h1,continuousWithinAt_Ioi_iff_Ici.mp (hr x)⟩
  refine analytic_inverse (ha _) ?_ hc hin hm
  intro hd'
  exact hx' (Or.inr ⟨T x,⟨⟨hm (by linarith [hx.1]),hm hx.2⟩,hd'⟩,hin x⟩)
end Wits.Dual

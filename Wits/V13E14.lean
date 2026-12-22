/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13Trace

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

open Trace Packet Reference

theorem left_nonnegative (p : Parameters) {r u g : ℝ} (hs : Measurable T)
    (hg : 0 < g) (hl : ∀ x < r, T x ≤ u-g) (z : ℝ) :
    0 ≤ Trace.U p.source (Iic r) T u z := by
  have ha : p.source (Iic r) ≠ 0 := by
    intro hh
    have h := gaussianReal_absolutelyContinuous' 0 p.Vpos (measure_mono_null Iio_subset_Iic_self hh)
    simp at h
  have hb : p.source (Iic r)ᶜ ≠ 0 := by
    rw [compl_Iic]
    intro hh
    have h := gaussianReal_absolutelyContinuous' 0 p.Vpos hh
    simp at h
  have hx := kept_upper ha hs hl (u+z)
  exact mul_nonneg (div_pos (P_pos ha hb hs _) (phi_pos _ _)).le (by linarith)

theorem E14_explicit (ht : pair classical T) :
    ∃ r ∈ Ioo (-5.4 : ℝ) 5.4, 1 < T r - leftSignal T r ∧
      (∀ x < r, T x ≤ T r-1) ∧ (∀ x > r, T r ≤ T x) ∧
      (let V := R (classical.fit T) (T r)
       let p₀ := -(1+1/(144*(|V|+1)))
       p₀ < -1 ∧ 1*p₀ ≤ Trace.U classical.source (Iic r) T (T r) (-1) ∧
       (∀ z ∈ Icc (-5:ℝ) (-1), p₀+Real.exp (1*(z-(-1))) < 0) ∧
       |V|+1 ≤ lower 1 p₀ (-1) ∧ V < lower 1 p₀ (-1)) := by
  obtain ⟨r,hr,hg⟩ := TableBound.actual_center T ht
  have hm : StrictMono T := (classical.lemma_2_2 ht.1 ht.2.1 ht.2.2.1).2.2.2.1
  have hl : ∀ x < r, T x ≤ T r-1 := by
    intro x hx
    have hb : BddAbove (T '' Iio r) := ⟨T r, by rintro _ ⟨s,hs,rfl⟩; exact (hm hs).le⟩
    have he : T x ≤ leftSignal T r := le_csSup hb (mem_image_of_mem T hx)
    linarith
  refine ⟨r,hr,hg,hl,fun _ hx => (hm hx).le,?_⟩
  let V := R (classical.fit T) (T r)
  obtain ⟨hp,hd,hv⟩ := failure_size V
  exact ⟨hp, (show 1*(-(1+1/(144*(|V|+1)))) ≤ 0 by linarith).trans
    (left_nonnegative classical ht.1.sig one_pos hl (-1)),hd,hv,
    lt_of_lt_of_le (by linarith [le_abs_self V]) hv⟩

theorem E14_false :
    ¬ (∀ T, pair classical T → ∀ r ∈ Ioo (-5.4:ℝ) 5.4, 1 < T r - leftSignal T r →
         ∀ z₀ p₀ : ℝ, -5 ≤ z₀ → z₀ < 0 → test classical T r 1 z₀ p₀) := by
  intro h
  obtain ⟨T,ht⟩ := pair_exists classical
  obtain ⟨r,hr,hg,_,_,_,hu,_,_,hbad⟩ := E14_explicit ht
  exact (not_le.mpr hbad) (h T ht r hr hg (-1) _ (by norm_num) (by norm_num) hu)

theorem E14_corrected (p : Parameters) (hs : Measurable T)
    (hi : Integrable (fun x => T x^2) p.source)
    {g r u : ℝ} (hg : 0 < g) (hl : ∀ x < r, T x ≤ u-g) (hr : ∀ x > r, u ≤ T x) :
    (∀ z < 0, barrier (Trace.F p.source (Iic r) T u z) (-z) ≤ max (u-p.fit T (u+z)) 0) ∧
    (∀ z₀ p₀ : ℝ, -5 ≤ z₀ → z₀ < 0 → 0 ≤ p₀ →
       g*p₀ ≤ Trace.U p.source (Iic r) T u z₀ → lower g p₀ z₀ ≤ R (p.fit T) u) :=
  Trace.lemma_S4_5 p hs hi hg hl hr

theorem E14_use (p : Parameters) (hs : Measurable T)
    (hi : Integrable (fun x => T x^2) p.source)
    {g r u z₀ p₀ V : ℝ} (hg : 0 < g) (hl : ∀ x < r, T x ≤ u-g)
    (hr : ∀ x > r, u ≤ T x) (hz : z₀ ∈ Icc (-3.5:ℝ) (-0.8)) (hp : 0 < p₀)
    (hv : R (p.fit T) u ≤ V) (hbad : V < lower g p₀ z₀) :
    Trace.U p.source (Iic r) T u z₀ < g*p₀ := by
  by_contra! h
  exact (not_le.mpr hbad) (((E14_corrected p hs hi hg hl hr).2 z₀ p₀
    (by linarith [hz.1]) (by linarith [hz.2]) hp.le h).trans hv)

end Wits.Gaussian.V13

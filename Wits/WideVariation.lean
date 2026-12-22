/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideMany

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}

def variation (p : Parameters) (T : ℝ → ℝ) (M : ℝ) :=
  (∑ r ∈ points T (M*p.σ), height T r)/p.σ

theorem height_bound (ht : T ∈ p.canonical) (hM : 0 < M) (he : 0 < ε)
    (hx : x < -M) (hy : M < y)
    (hu : -(M+ε)*p.σ ≤ T (p.σ*x)) (hv : T (p.σ*y) ≤ (M+ε)*p.σ) :
    variation p T M ≤ 2*(M+ε) := by
  let C := points T (M*p.σ)
  have hj (r) (hr : r ∈ C) : r ∈ Gain.jumps T :=
    sub_pos.mp (((point_iff ht _ _).mp hr).2)
  have hd : (C : Set ℝ).PairwiseDisjoint (skipped T) := by
    intro r hr s hs h
    exact disjoint_skips ht (i := ⟨r,hj r hr⟩) (j := ⟨s,hj s hs⟩)
      (fun he => h (congrArg Subtype.val he))
  have hp := p.hs
  have hh : (⋃ r ∈ C, skipped T r) ⊆ Icc (-(M+ε)*p.σ) ((M+ε)*p.σ) := by
    intro z hz
    obtain ⟨r,hr,hz⟩ := mem_iUnion₂.mp hz
    have h := abs_le.mp (((point_iff ht _ _).mp hr).1)
    have hm := (Gain.target ht).inc.monotone
    have h1 : p.σ*x < r := by nlinarith [h.1]
    have h2 : r ≤ p.σ*y := by nlinarith [h.2]
    have h3 : T (p.σ*x) ≤ leftSignal T r :=
      le_csSup (hm.map_bddAbove bddAbove_Iio) ⟨_,h1,rfl⟩
    exact ⟨hu.trans (h3.trans hz.1.le),hz.2.le.trans ((hm h2).trans hv)⟩
  have heq (r) (hr : r ∈ C) : volume.real (skipped T r) = height T r := by
    exact Real.volume_real_Ioo_of_le (le_of_lt (show leftSignal T r < T r from hj _ hr))
  have hh' := measureReal_mono (μ := volume) hh measure_Icc_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioo)
      (fun r _ => (measure_mono (show skipped T r ⊆ Icc (leftSignal T r) (T r) from Ioo_subset_Icc_self)).trans_lt measure_Icc_lt_top |>.ne),
    Real.volume_real_Icc_of_le (by nlinarith)] at hh'
  unfold variation
  rw [div_le_iff₀ hp]
  apply le_trans _ (hh'.trans_eq (by ring :
     (M+ε)*p.σ - -(M+ε)*p.σ = 2*(M+ε)*p.σ))
  exact le_of_eq (Finset.sum_congr rfl (fun r hr => (heq r hr).symm))

theorem variation_limit (hg : Regime P A) (hc : ∀ n, U n ∈ (P n).canonical) (hM : 0 < M) :
    upperAt (fun n => variation (P n) (U n) M) (2*M) := by
  intro r hr
  have he : 0 < (r-2*M)/4 := by linarith
  filter_upwards [side_points hg hc hM he] with n hn
  obtain ⟨x,y,hx,hy,hu,hv⟩ := hn
  exact (height_bound (hc n) hM he hx hy hu hv).trans_lt (by linarith)
end Wits.Gaussian.Wide

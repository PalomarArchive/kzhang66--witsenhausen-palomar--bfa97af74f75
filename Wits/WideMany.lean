/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideWindow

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

theorem many (hg : Regime P A) (hc : ∀ n, U n ∈ (P n).canonical)
    (hM : 0 < M) (hγ : 0 < γ) (hγ' : γ < 4) :
    lowerAt (fun n => frequency (P n) (U n) (A n) M γ) (M/2) := by
  intro c hr
  have hf : Continuous (fun e => opening e * c) := by unfold opening;fun_prop
  have ht := (hf.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hex : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε ≤ 1 ∧ opening ε*c < 2*M :=
    by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
        ht.eventually (gt_mem_nhds (by unfold opening;linarith : opening 0*c < 2*M))]
        with e he he' he''
      exact ⟨he,he',he''⟩
  obtain ⟨ε,he,he',hε⟩ := hex.exists
  have hl := ((tendsto_const_nhds (x := 2*M)).sub ((reciprocal hg).const_mul (opening ε))).sub
    ((bad_limit hg hc M he).const_mul 2)
  rw [mul_zero,sub_zero,mul_zero,sub_zero] at hl
  filter_upwards [window_cover hg hc hM he he' hγ hγ',hl.eventually (lt_mem_nhds hε)] with n hn hh
  apply lt_of_mul_lt_mul_left _ (by unfold opening; positivity : 0 ≤ opening ε)
  exact hh.trans_le (by linarith only [hn])

theorem side_points (hg : Regime P A) (hc : ∀ n, U n ∈ (P n).canonical)
    (hM : 0 < M) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ x y, x < -M ∧ M < y ∧
      -(M+ε)*(P n).σ ≤ U n ((P n).σ*x) ∧ U n ((P n).σ*y) ≤ (M+ε)*(P n).σ := by
  have hq := bad_limit hg hc (M+ε/2) zero_lt_one
  filter_upwards [hq.eventually (gt_mem_nhds (half_pos he)),
    (reciprocal hg).eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε/6)),
    hg.large.eventually (eventually_gt_atTop 0)] with n hn hv ha
  let D := bad (P n) (U n) (A n) (M+ε/2) 1
  have hx : ¬ Ico (-(M+ε/2)) (-M) ⊆ D := by
    intro h
    have h' := (measureReal_mono h (bad_finite _ _ _ _ _)).trans_lt hn
    rw [Real.volume_real_Ico_of_le (by linarith)] at h'
    linarith
  have hy : ¬ Ioc M (M+ε/2) ⊆ D := by
    intro h
    have h' := (measureReal_mono h (bad_finite _ _ _ _ _)).trans_lt hn
    rw [Real.volume_real_Ioc_of_le (by linarith)] at h'
    linarith
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hx
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hy
  have hx'' : excess (P n) (U n) (A n) x < 1 := lt_of_not_ge
    (fun h => hx' ⟨⟨hx.1,by linarith [hx.2]⟩,h⟩)
  have hy'' : excess (P n) (U n) (A n) y < 1 := lt_of_not_ge
    (fun h => hy' ⟨⟨by linarith [hy.1],hy.2⟩,h⟩)
  have hp := (P n).hs
  rw [div_lt_iff₀ hp] at hv
  exact ⟨x,y,hx.2,hy.1,by nlinarith [hx.1,(abs_le.mp (near_move ha zero_lt_one hx'')).1],
    by nlinarith [hy.2,(abs_le.mp (near_move ha zero_lt_one hy'')).2]⟩
end Wits.Gaussian.Wide


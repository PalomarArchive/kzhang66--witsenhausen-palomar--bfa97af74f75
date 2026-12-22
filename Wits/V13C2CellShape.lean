/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13C2Traces

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

open Branch
variable {D : Branch p a b}
namespace Probe
variable {H : Probe D} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

theorem all_zone {Q : ℕ → ℝ → Prop}
    (h : ∀ (k : ℕ → ℕ) (X : ℕ → ℝ) (z : ℝ), Tendsto k atTop atTop →
       (∀ n, X n ∈ zone) → Tendsto X atTop (𝓝 z) → ∀ᶠ n in atTop, Q (k n) (X n)) :
    ∀ᶠ n in atTop, ∀ z ∈ zone, Q n z := by
  by_contra hn
  have hf := not_eventually.mp hn
  have hh : ∀ n : ℕ, ∃ m ≥ n, ∃ z ∈ zone, ¬ Q m z := by
    intro n
    obtain ⟨m,hm,hml⟩ := (hf.and_eventually (eventually_ge_atTop n)).exists
    push_neg at hm
    exact ⟨m,hml,hm⟩
  choose k hk s hs hd using hh
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨z,_,j,hj,he⟩ := isCompact_Icc.tendsto_subseq hs
  obtain ⟨i,hi⟩ := (h (k ∘ j) (s ∘ j) z (ht.comp hj.tendsto_atTop) (fun n => hs (j n)) he).exists
  exact hd (j i) hi

theorem Zoom.standard (Z : D.Zoom M r x)
    (hz : ∀ n, X n ∈ zone) (ht : Tendsto X atTop (𝓝 z)) :
    Tendsto (fun n => H.remainder (M n) (r n) (X n) / ((M n).width (r n))^2 -
      res 1 (H.q ((M n).atZ (r n) 0)) (X n)) atTop (𝓝 0) := by
  have hr := D.dens_pos x Z.base
  have hh := (Zoom.separate_residual (H := H) Z hz ht).div
    (Z.scale.pow 2) (by positivity)
  have he : res 1 (H.bend x) z / (1/D.ρ x)^2 = res 1 (H.q x) z := by
    unfold res bend
    field_simp
  rw [he] at hh
  have hv := Z.at_z H.smooth.cont (X := fun _ => 0) (fun _ => ⟨by norm_num,by norm_num⟩)
  have hc : Tendsto (fun n => res 1 (H.q ((M n).atZ (r n) 0)) (X n)) atTop
      (𝓝 (res 1 (H.q x) z)) :=
    (hv.div_const 2).mul ((ht.pow 2).sub_const _)
  have hk := hh.sub hc
  rw [sub_self] at hk
  apply hk.congr'
  filter_upwards with n
  simp only [Pi.div_apply,Pi.sub_apply]
  have hn := (M n).hn
  rw [mul_pow,mul_div_mul_left _ _ (by positivity : (L n:ℝ)^2 ≠ 0)]

theorem independent_expansion (hl : Tendsto L atTop atTop) (hg : ∀ n, D.graded (M n)) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ i < L n, ∀ z ∈ zone,
      |H.remainder (M n) i z - res ((M n).width i) (H.q ((M n).atZ i 0)) ((M n).width i*z)| <
        c*((M n).width i)^2 := by
  apply all_cells hl hg
  intro k i x _ Z
  apply all_zone
  intro j Y z hj hz ht
  have hh := Zoom.standard (H := H) (Z.sub hj) hz ht
  filter_upwards [hh.abs.eventually_lt_const (by rwa [abs_zero] : |(0:ℝ)| < c)] with n hn
  simp only [Function.comp_apply] at hn
  have hw := (M (k (j n))).positive (Z.index (j n))
  rw [←div_lt_iff₀ (sq_pos_of_pos hw), ← abs_of_pos (sq_pos_of_pos hw), ← abs_div] 
  apply lt_of_eq_of_lt _ hn
  congr 1
  unfold res
  field_simp
end Probe
end Wits.Gaussian.Spline.Off

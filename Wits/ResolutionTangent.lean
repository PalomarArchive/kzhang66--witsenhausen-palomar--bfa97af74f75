/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionCurve

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

variable {a b d : ℝ} {E s : ℝ → ℝ}
theorem support_sq (h0 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, E x+s x*(y-x) ≤ E y)
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → 2*d*(y-x) ≤ s y-s x) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, E x+s x*(y-x)+d*(y-x)^2 ≤ E y := by
  have ht (n : ℕ) : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      E x+s x*(y-x)+(1-(1/2:ℝ)^n)*d*(y-x)^2 ≤ E y := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      intro x hx y hy
      let z := (x+y)/2
      have hz : z ∈ Icc a b := ⟨by unfold z; linarith [hx.1,hy.1],
        by unfold z;linarith [hx.2,hy.2]⟩
      have h : 2*d*(z-x)*(y-z) ≤ (s z-s x)*(y-z) := by
        rcases le_total x y with h|h
        · exact mul_le_mul_of_nonneg_right (hd x hx z hz (by unfold z;linarith))
            (by unfold z;linarith)
        apply mul_le_mul_of_nonpos_right _ (by unfold z;linarith)
        linarith only [hd z hz x hx (by unfold z;linarith)]
      have h1 := ih x hx z hz
      have h2 := ih z hz y hy
      rw [pow_succ]
      unfold z at *
      linarith only [h,h1,h2]
  intro x hx y hy
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  have hs := (((hp.const_sub 1).mul_const d).mul_const ((y-x)^2)).const_add (E x+s x*(y-x))
  rw [sub_zero,one_mul] at hs
  exact le_of_tendsto hs (.of_forall fun n => ht n x hx y hy)

theorem center_sq (hab : a ≤ b) (hc : Continuous E) (hn : ∀ x, 0 ≤ E x)
    (h0 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, E x+s x*(y-x) ≤ E y)
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → 2*d*(y-x) ≤ s y-s x) :
    ∃ m ∈ Icc a b, ∀ x ∈ Icc a b, d*(x-m)^2 ≤ E x := by
  obtain ⟨m,hm,hl⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc.continuousOn
  refine ⟨m,hm,fun x hx => ?_⟩
  let z (t : ℝ) := m+t*(x-m)
  have hz : Continuous (fun t => d*(x-z t)^2) := by unfold z;fun_prop
  have he := (hz.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [show z 0 = m by simp [z]] at he
  apply le_of_tendsto he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht'
  change 0 < t at ht
  change t < 1 at ht'
  have hzt : z t ∈ Icc a b := by
    unfold z
    constructor
    · nlinarith [hm.1,hx.1]
    · nlinarith [hm.2,hx.2]
  have hs : 0 ≤ s (z t)*(x-m) := by
    apply le_of_mul_le_mul_left _ ht
    have hg := h0 (z t) hzt m hm
    have hu : E m ≤ E (z t) := hl hzt
    unfold z at *
    linarith only [hg,hu]
  have h1 := support_sq h0 hd (z t) hzt x hx
  have h2 := hn (z t)
  have h3 := mul_nonneg (sub_nonneg.mpr ht'.le) hs
  unfold z at *
  linarith only [h1,h2,h3]

end Wits.Gaussian.Resolution

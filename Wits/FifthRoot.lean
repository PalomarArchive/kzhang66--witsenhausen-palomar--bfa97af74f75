/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SplineCell

@[expose] public section
/- v8 L679-683. The infimum over strictly positive continuous densities,
   including profiles that vanish on subintervals or everywhere. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Gaussian.Spline
set_option maxHeartbeats 1200000
variable {D : Set ℝ} {A ρ : ℝ → ℝ}
def coeff (D : Set ℝ) (A ρ : ℝ → ℝ) :=
  (∫ x in D, A x^5 / ρ x^4)/720
def scores (D : Set ℝ) (A : ℝ → ℝ) := {r : ℝ | ∃ ρ : ℝ → ℝ, ContinuousOn ρ D ∧
  (∀ x ∈ D, 0 < ρ x) ∧ (∫ x in D, ρ x) = 1 ∧ r = coeff D A ρ}
theorem fifth_young {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hr : 0 ≤ r) :
    5*r^4*a-4*r^5*b ≤ a^5/b^4 := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (sq_nonneg (a-r*b)) (show 0 ≤ a^3+2*a^2*(r*b)+3*a*(r*b)^2+
    4*(r*b)^3 by positivity)]
theorem coefficient_lower (hc : IsCompact D) (ha : ContinuousOn A D) (hn : ∀ x ∈ D, 0 ≤ A x)
    (hr : ContinuousOn ρ D) (hp : ∀ x ∈ D, 0 < ρ x) (hi : (∫ x in D, ρ x) = 1) :
    (∫ x in D, A x)^5 / 720 ≤ coeff D A ρ := by
  let r := ∫ x in D, A x
  have hz : 0 ≤ r := setIntegral_nonneg hc.measurableSet hn
  have ia := ha.integrableOn_compact hc (μ := volume)
  have ir := hr.integrableOn_compact hc (μ := volume)
  have ic := ((ha.pow 5).div (hr.pow 4)
    (fun x hx => (pow_pos (hp x hx) 4).ne')).integrableOn_compact hc (μ := volume)
  have h := integral_mono_ae ((ia.const_mul (5*r^4)).sub (ir.const_mul (4*r^5))) ic
    (by filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
        exact fifth_young (hn x hx) (hp x hx) hz)
  simp only [Pi.sub_apply,Pi.pow_apply,Pi.div_apply] at h
  rw [integral_sub (ia.const_mul _) (ir.const_mul _),integral_const_mul,integral_const_mul,hi] at h
  unfold coeff r at *
  linarith

theorem coefficient_competitor (hc : IsCompact D) (hd : 0 < volume.real D)
    (ha : ContinuousOn A D) (hn : ∀ x ∈ D, 0 ≤ A x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ scores D A, r ≤ ((∫ x in D, A x)+δ*volume.real D)^5/720 := by
  let B := fun x => A x + δ
  let m := (∫ x in D, A x)+δ*volume.real D
  have hb : ContinuousOn B D := ha.add continuousOn_const
  have hp (x) (hx : x ∈ D) : 0 < B x := add_pos_of_nonneg_of_pos (hn x hx) hδ
  have hm : 0 < m := add_pos_of_nonneg_of_pos (setIntegral_nonneg hc.measurableSet hn) (mul_pos hδ hd)
  have im : (∫ x in D, B x) = m := by
    unfold B m
    rw [integral_add (ha.integrableOn_compact hc) (continuousOn_const.integrableOn_compact hc),
      setIntegral_const,smul_eq_mul,mul_comm δ]
  let q := fun x => B x / m
  have hq : ContinuousOn q D := hb.div_const m
  have hq' (x) (hx : x ∈ D) : 0 < q x := div_pos (hp x hx) hm
  refine ⟨coeff D A q,⟨q,hq,hq',?_,rfl⟩,?_⟩
  · unfold q;rw [integral_div,im,div_self hm.ne']
  have hi := ((ha.pow 5).div (hq.pow 4)
    (fun x hx => (pow_pos (hq' x hx) 4).ne')).integrableOn_compact hc (μ := volume)
  have hu : (∫ x in D, A x^5 / q x^4) ≤ ∫ x in D, B x * m^4 := by
    apply integral_mono_ae hi ((hb.integrableOn_compact hc).mul_const _)
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    change A x ^5 / q x ^4 ≤ _
    rw [div_le_iff₀ (pow_pos (hq' x hx) 4)]
    apply (pow_le_pow_left₀ (hn x hx) (show A x ≤ B x by unfold B;linarith) 5).trans_eq
    unfold q
    field_simp
  rw [integral_mul_const,im] at hu
  change (∫ x in D, A x ^5 / q x^4)/720 ≤ m^5/720
  linarith

theorem fifth_root_infimum (hc : IsCompact D) (hd : 0 < volume.real D)
    (ha : ContinuousOn A D) (hn : ∀ x ∈ D, 0 ≤ A x) :
    sInf (scores D A) = (∫ x in D, A x)^5/720 := by
  have hl : ∀ r ∈ scores D A, (∫ x in D, A x)^5/720 ≤ r := by
    rintro r ⟨q,hq,hp,hi,rfl⟩
    exact coefficient_lower hc ha hn hq hp hi
  apply le_antisymm
  · let f := fun t => ((∫ x in D, A x)+t*volume.real D)^5/720
    have h : Tendsto f (𝓝[>] 0) (𝓝 ((∫ x in D, A x)^5/720)) := by
      have he : Continuous f := by unfold f;fun_prop
      simpa [f] using (he.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    apply le_of_tendsto_of_tendsto tendsto_const_nhds h
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨r,hr,hu⟩ := coefficient_competitor hc hd ha hn (show 0 < δ from hδ)
    exact (csInf_le ⟨_,hl⟩ hr).trans hu
  · obtain ⟨r,hr,_⟩ := coefficient_competitor hc hd ha hn zero_lt_one
    exact le_csInf ⟨r,hr⟩ hl

theorem fifth_root_of_profile {a : ℝ} (ha : 0 ≤ a) : (a ^ (1/5:ℝ)) ^ 5 = a := by
  rw [← Real.rpow_mul_natCast ha]
  norm_num
end Wits.Gaussian.Spline

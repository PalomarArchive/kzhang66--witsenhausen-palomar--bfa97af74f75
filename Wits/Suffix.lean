/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Replacement

@[expose] public section
/- S3.6, absolute-coordinate version used in S4. Here g stands for
   a+γ(q), u for a+d, v for the replacement signal, and l can be a+1.
   The signal T is unrestricted to the right of r. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.Packet
set_option maxHeartbeats 1000000

theorem post_upper {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ}
    (he : ∀ᵐ u ∂ν, u ≤ g) (y : ℝ) : post ν y ≤ g := by
  rw [post,div_le_iff₀ (Zpos ν y),Z,← integral_const_mul]
  apply integral_mono_ae (Mint ν y) ((Zint ν y).const_mul g)
  filter_upwards [he] with u hu
  exact mul_le_mul_of_nonneg_right hu (Wpos y u).le

theorem kept_upper {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {r g : ℝ} {T : ℝ → ℝ} (ha : μ (Iic r) ≠ 0) (hs : Measurable T)
    (ht : ∀ x < r, T x ≤ g) (y : ℝ) : H μ (Iic r) T y ≤ g := by
  letI := cond_isProbabilityMeasure ha
  letI : IsProbabilityMeasure (kept μ (Iic r) T) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  apply post_upper
  unfold kept
  apply (ae_map_iff hs.aemeasurable measurableSet_Iic).mpr
  have hh : ∀ᵐ x ∂μ, x ≠ r := by
    rw [ae_iff]
    simp
  have hl : ∀ᵐ x ∂ProbabilityTheory.cond μ (Iic r), x ≠ r :=
    hh.filter_mono cond_absolutelyContinuous.ae_le
  filter_upwards [ae_cond_mem measurableSet_Iic,hl] with x hx hn
  exact ht x (lt_of_le_of_ne hx hn)

theorem lemma_S3_6 (p : Parameters) {T : ℝ → ℝ}
    (hT : Admissible p.source T (post (p.source.map T)))
    (ho : p.cost T (post (p.source.map T)) = p.optimum)
    {r g : ℝ} (hg : ∀ x < r, T x ≤ g) :
    let h := post (p.source.map T)
    let A := Iic r
    let ν := ProbabilityTheory.cond p.source (Ioi r)
    (∀ v : ℝ, (∫ x, row (p.k^2) (R h) x (T x) ∂ν) + L p.source A T h ≤
      p.k^2*(∫ x, (v-x)^2 ∂ν)+∫ y, harm (P p.source A T y) (φ v y)*(v-H p.source A T y)^2) ∧
    (∀ u l w : ℝ, g ≤ u → 0 ≤ w →
      (u-g)^2*(∫ y in Ici l, harm (P p.source A T y) (w*φ u y)) - w*R h u ≤
        L p.source A T h) := by
  have hx := p.source_moment.1
  have hi := signal_moment hx hT
  have hs := hT.sig
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have ha : p.source (Iic r) ≠ 0 := by
    intro hh
    have h := gaussianReal_absolutelyContinuous' 0 p.Vpos (measure_mono_null Iio_subset_Iic_self hh)
    simp at h
  have hb : p.source (Iic r)ᶜ ≠ 0 := by
    rw [compl_Iic]
    intro hh
    have h := gaussianReal_absolutelyContinuous' 0 p.Vpos hh
    simp at h
  letI := cond_isProbabilityMeasure ha
  have hc := post_cont (p.source.map T)
  have hp := post_growth hi.2.1
  have hm := moment_policy (cond_integrable ha hx) hs (cond_integrable ha hi.1)
    hc (Real.sqrt_nonneg _) hp
  constructor
  · intro v
    simpa only [compl_Iic] using replacement measurableSet_Iic ha hb hx hT ho p.Kpos
      hc (Real.sqrt_nonneg _) hp v
  · intro u l w hu hw
    exact loss_lower ha hb hm hc (Real.sqrt_nonneg _) hp
      (fun y _ => kept_upper ha hs hg y) hu hw
end Wits.Gaussian.Packet

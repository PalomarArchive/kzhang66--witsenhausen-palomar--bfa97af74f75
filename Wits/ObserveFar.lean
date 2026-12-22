/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveShift

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {p : Parameters} {S T h d : ℝ → ℝ}

theorem compare_bill (ht : T ∈ p.canonical) (u v : ℝ) :
    bill (p.fit T) u v ≤ 4*(u-v)^2+3*(R (p.fit T) u + R (p.fit T) v) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hi (a : ℝ) : Integrable (fun z => (a-p.fit T (a+z))^2) noise :=
    R_integrable (post_cont _) (by have := p.hs;positivity) (Remote.canonical_policy ht).recv a
  let f := fun z => (u-p.fit T (u+z))^2+(v-p.fit T (v+z))^2
  have hf : Integrable f noise := (hi u).add (hi v)
  have hj : Integrable (fun z => 4*(u-v)^2+3*f z) noise :=
    (integrable_const _).add (hf.const_mul 3)
  have he : bill (p.fit T) u v ≤ ∫ z, 4*(u-v)^2+3*f z ∂noise := by
    apply integral_mono_of_nonneg (.of_forall fun z => add_nonneg (sq_nonneg _) (sq_nonneg _)) hj
    filter_upwards with z
    unfold f
    linarith only [sq_nonneg ((p.fit T (u+z)-u)-(u-v)),
      sq_nonneg ((u-v)-(v-p.fit T (v+z))),sq_nonneg ((p.fit T (u+z)-u)-(v-p.fit T (v+z)))]
  rw [integral_add (integrable_const _) (hf.const_mul 3),integral_const_mul (3:ℝ),
    integral_const,probReal_univ,one_smul] at he
  unfold f at he
  rw [integral_add (hi u) (hi v)] at he
  exact he

theorem linear (ht : T ∈ p.canonical) (x : ℝ) : |T x| ≤ H p*(1+|x|) := by
  unfold H
  linarith [(Remote.canonical_policy ht).sig x,mul_nonneg p.hs.le (abs_nonneg x),p.hs,abs_nonneg x]

def outer (p : Parameters) := 64/p.k^2+3
theorem far_bill (ht : T ∈ p.canonical) {x u : ℝ}
    (hu : H p*(1+|x|) < |u|) :
    bill (p.fit T) u (T x) ≤ outer p*toll p T x u := by
  obtain ⟨h1,h2⟩ := far_penalty ht hu
  have he : (u-T x)^2 ≤ 4*u^2 := by
    have h3 := sq_le_sq.mpr ((linear ht x).trans hu.le)
    linarith [sq_nonneg (u+T x)]
  have h3 : R (p.fit T) u + R (p.fit T) (T x) ≤ toll p T x u := by
    unfold row at h2
    linarith only [h1,h2,mul_nonneg p.Kpos.le (sq_nonneg (T x-x))]
  have h4 : 16*u^2 ≤ 64/p.k^2*toll p T x u := by
    rw [div_mul_eq_mul_div,le_div_iff₀ p.Kpos]
    linarith only [h1,R_nn (p.fit T) u]
  unfold outer
  linarith only [compare_bill ht u (T x),he,h3,h4]

end Wits.Gaussian.Observe

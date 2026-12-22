/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideNormalize

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}

theorem good_apart : ∀ᶠ a : ℝ in atTop, ∀ p : Parameters, ∀ S h : ℝ → ℝ,
    Admissible p.source S h →
    apart (p.σ/a) (1/a^2) (spacing a) (good p S a) (move p S a) := by
  filter_upwards [separation,eventually_gt_atTop (0:ℝ)] with a hh ha
  intro p S h hp x hx y hy
  have he : p.σ/a*(x-y)+(move p S a x-move p S a y) =
      (S (p.σ*x)-S (p.σ*y))/a := by unfold move;ring
  rw [he,abs_div,abs_of_pos ha,div_lt_iff₀ ha,lt_div_iff₀ ha,show 1/a^2*a = 1/a by
    field_simp]
  obtain ⟨hm,hi⟩ := finite hp
  exact hh (p.fit S) hm _ _ ⟨hi _,hx⟩ ⟨hi _,hy⟩

theorem test_int (hf : Test F B) {e : ℝ → ℝ} (he : Measurable e) :
    Integrable (fun x => F (x,e x)) noise := by
  apply (integrable_const B).mono' (hf.cont.measurable.comp
    (measurable_id.prodMk he)).aestronglyMeasurable
  filter_upwards with x
  change ‖F (x,e x)‖ ≤ B
  rw [Real.norm_eq_abs,abs_of_nonneg (hf.nn _)]
  exact hf.le _

theorem discard (hp : Admissible p.source S h) (ha : 0 < a) (hk : K a = p.k^2)
    (hf : Test F B) :
    (∫ x, F (x,move p S a x) ∂noise) ≤
      (∫ x in good p S a, F (x,move p S a x) ∂noise) + B/(2*a^2)*amount p S h a := by
  have ht := test_int hf (move_meas hp.sig a p)
  have hg := good_meas hp a
  obtain ⟨hi,he⟩ := Resolution.scaled_cost (fitted_admissible p.source_moment.1 hp)
  change (∫ z, Remote.score p S (p.fit S) (p.σ*z) ∂noise) = p.cost S (p.fit S) at he
  change Integrable (fun z => Remote.score p S (p.fit S) (p.σ*z)) noise at hi
  have hB := hf.bound
  have hK := p.Kpos
  let c := B/(2*a^2)/(p.k^2*a^2)
  have hc : 0 ≤ c := by unfold c; positivity
  have hh : (∫ x, F (x,move p S a x) ∂noise) ≤
      (∫ x in good p S a, F (x,move p S a x) ∂noise) + c*p.cost S (p.fit S) := by
    rw [← he,← integral_indicator hg,← integral_const_mul,
      ← integral_add (ht.indicator hg) (hi.const_mul c)]
    apply integral_mono ht ((ht.indicator hg).add (hi.const_mul c))
    intro x
    dsimp only [Pi.add_apply]
    by_cases hx : x ∈ good p S a
    · rw [indicator_of_mem hx]
      exact le_add_of_nonneg_right (mul_nonneg hc (Central.nonnegative p S _))
    rw [indicator_of_notMem hx,zero_add]
    apply (hf.le _).trans
    have hz : 2*K a*a^4 < R (p.fit S) (S (p.σ*x)) := lt_of_not_ge hx
    rw [hk] at hz
    apply le_trans _ (mul_le_mul_of_nonneg_left (hz.le.trans
      (le_add_of_nonneg_left (by positivity :
        0 ≤ p.k^2*(S (p.σ*x)-p.σ*x)^2))) hc)
    unfold c
    apply le_of_eq
    have hk0 := p.hk
    field_simp
  apply hh.trans
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (refit p.source_moment.1 hp (p.k^2)) hc).trans_eq
  unfold amount c cost
  ring
end Wits.Gaussian.Wide

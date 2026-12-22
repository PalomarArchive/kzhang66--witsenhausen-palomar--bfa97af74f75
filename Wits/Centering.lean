/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FiniteTests
public import Wits.Strictness

@[expose] public section
/- Lemma 2.2. Translation of the actual control pair, Gaussian symmetry
   and the independent-copy comparison for any minimizing row. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Wits.Gaussian.Parameters
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
variable (p : Parameters) {S h : ℝ → ℝ}

theorem source_mean : (∫ x, x ∂p.source) = 0 := by
  have he : p.source.map (fun x => (-1:ℝ)*x) = p.source := by
    unfold source
    rw [gaussianReal_map_const_mul]
    norm_num
  have he' := integral_map (φ := fun x : ℝ => (-1:ℝ)*x) (μ := p.source) (measurable_const.mul measurable_id :
    Measurable (fun x : ℝ => (-1:ℝ)*x)).aemeasurable
    (measurable_id.aestronglyMeasurable (f := id))
  rw [he] at he'
  simp only [id_eq,neg_one_mul,integral_neg] at he'
  rw [integral_neg (f := fun x : ℝ => x)] at he'
  linarith

theorem first_moment (ha : Admissible p.source S h) : Integrable S p.source :=
  ((memLp_two_iff_integrable_sq ha.sig.aestronglyMeasurable).mpr
    (signal_moment p.source_moment.1 ha).1).integrable (by norm_num)

theorem translation (ha : Admissible p.source S h) (b : ℝ) :
    let T := fun x => S x-b
    let d := fun y => h (y+b)-b
    Admissible p.source T d ∧
      p.cost T d = p.cost S h + p.k^2*(b^2-2*b*(∫ x, S x ∂p.source)) := by
  let T := fun x => S x-b
  let d := fun y => h (y+b)-b
  have hf : squareErr T d = squareErr S h := by
    ext w
    unfold squareErr d T
    rw [show S w.1-b+w.2+b = S w.1+w.2 by ring]
    ring
  have hx : Integrable (fun x => x) p.source :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr p.source_moment.1).integrable
      (by norm_num)
  have hi := p.first_moment ha
  have he : (fun x => (T x-x)^2) =
      fun x => (S x-x)^2-2*b*S x+2*b*x+b^2 := by
    ext x
    unfold T
    ring
  have hm := ha.sig
  have hn := ha.recv
  have hj : Integrable (fun x => (S x-x)^2-2*b*S x) p.source := ha.effort.sub (hi.const_mul (2*b))
  have hk : Integrable (fun x => (S x-x)^2-2*b*S x+2*b*x) p.source := hj.add (hx.const_mul (2*b))
  refine ⟨⟨hm.sub measurable_const,(hn.comp (measurable_id.add measurable_const)).sub
    measurable_const,?_,?_⟩,?_⟩
  · change Integrable (fun x => (T x-x)^2) p.source
    rw [he]
    exact hk.add (integrable_const _)
  · change Integrable (squareErr T d) _
    rw [hf]
    exact ha.est
  · change p.cost T d = _
    unfold cost J
    rw [hf,he,integral_add hk (integrable_const _)]
    rw [integral_add hj (hx.const_mul _)]
    rw [integral_sub ha.effort (hi.const_mul _),integral_const_mul,integral_const_mul,p.source_mean]
    simp [Measure.real]
    ring

theorem centered (ha : Admissible p.source S h) (ho : p.cost S h = p.optimum) :
    (∫ x, S x ∂p.source) = 0 := by
  obtain ⟨ht,he⟩ := p.translation ha (∫ x, S x ∂p.source)
  have hl := (cost_lower p.Kpos ht).trans_eq he
  rw [ho] at hl
  unfold optimum at hl
  by_contra hf
  linarith [mul_pos p.Kpos (sq_pos_of_ne_zero hf)]

theorem row_envelope (ha : Admissible p.source S h)
    (ho : p.cost S h = p.optimum) {x v : ℝ} (hv : Opt (p.k^2) (R h) x v) :
    row (p.k^2) (R h) x v ≤ p.k^2*(x^2+(2*p.σ)^2) := by
  have hi := p.first_moment ha
  have ht := (signal_moment p.source_moment.1 ha).1
  have hr : Integrable (fun z => R h (S z)) p.source := ha.est.integral_prod_left
  have hm : (∫ z, (S z)^2 ∂p.source) ≤
      2*((∫ z, (S z-z)^2 ∂p.source)+p.σ^2) := by
    have hg := (signal_moment p.source_moment.1 ha).2.2
    rwa [integral_map ha.sig.aemeasurable (by apply Continuous.aestronglyMeasurable; fun_prop),
      p.source_moment.2] at hg
  have hcost := ho.le.trans ((cost_lower p.Kpos p.zero_policy.1).trans_eq p.zero_policy.2)
  unfold cost J at hcost
  rw [integral_prod _ ha.est] at hcost
  change p.k^2*(∫ z, (S z-z)^2 ∂p.source)+(∫ z, R h (S z) ∂p.source) ≤ _ at hcost
  let f := fun z => p.k^2*((S z)^2-2*x*S z+x^2)+R h (S z)
  have hh : Integrable (fun z => (S z)^2-2*x*S z) p.source := ht.sub (hi.const_mul (2*x))
  have hg : Integrable (fun z => (S z)^2-2*x*S z+x^2) p.source := hh.add (integrable_const (x^2))
  have hf : Integrable f p.source := (hg.const_mul _).add hr
  have hb := integral_mono (integrable_const (row (p.k^2) (R h) x v)) hf (fun z => by
    change row (p.k^2) (R h) x v ≤ f z
    unfold f
    rw [show (S z)^2-2*x*S z+x^2 = (S z-x)^2 by ring]
    exact hv _)
  unfold f at hb
  rw [integral_add (hg.const_mul _) hr,integral_const_mul] at hb
  rw [integral_add hh (integrable_const _)] at hb
  rw [integral_sub ht (hi.const_mul _),integral_const_mul,p.centered ha ho] at hb
  simp [Measure.real] at hb
  linarith [mul_le_mul_of_nonneg_left hm p.Kpos.le,
    integral_nonneg (μ := p.source) (f := fun z => R h (S z)) (fun z => R_nn _ _)]

theorem optimal_growth (ha : Admissible p.source S h)
    (ho : p.cost S h = p.optimum) {x v : ℝ} (hv : Opt (p.k^2) (R h) x v) :
    |v| ≤ 2*|x|+2*p.σ :=
  growth p.Kpos (R_nn _ _) (by have := p.hs; positivity) (p.row_envelope ha ho hv)

end Wits.Gaussian.Parameters

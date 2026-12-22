/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteLog

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
variable {p : Parameters} {T h : ℝ → ℝ}

theorem upper_square {u d v z x B : ℝ} (hd : 0 < d) (hd' : d ≤ 0.0402)
    (hu : 0 ≤ u) (hv : v ≤ 1.041*|x|+B) :
    -(v-(u+z))^2/2 ≤
      (-0.435*d*u^2+0.87*d*u*B-0.87*d*u*z)+0.99*(d*x^2)/2 := by
  have hq : 2*0.87*1.041*u*|x| ≤ 0.83*u^2+0.99*x^2 := by
    linarith only [sq_nonneg (0.911*u-0.9945*|x|),sq_abs x,sq_nonneg x,sq_nonneg u,
      mul_nonneg hu (abs_nonneg x)]
  have hb : 0.83*d ≤ 0.87*d-(0.87*d)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hd' hd.le,hd]
  linarith only [sq_nonneg (v-(u+z)+0.87*d*u),
    mul_le_mul_of_nonneg_right hb (sq_nonneg u),mul_le_mul_of_nonneg_left hq hd.le,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ d*u by positivity)]

theorem upper_growth (hp : Policy p T h) (hk : p.k ≤ 0.21) (hd : rate p ≤ 0.0402) :
    ∃ B, ∀ x, T x ≤ 1.041*|x|+B := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (tail_cone hp hk hd)
  refine ⟨|T b|,fun x => ?_⟩
  rcases le_total x b with hx|hx
  · linarith [(mono_choice p.Kpos hp.opt hx).trans (le_abs_self (T b)),abs_nonneg x]
  have h1 := (abs_le.mp (hb x hx).2.1).2
  have h2 : cone (rate p)*x ≤ 0.041*|x| := by
    have := rate_pos p
    unfold cone
    exact (mul_le_mul_of_nonneg_left (le_abs_self x) (by positivity : 0 ≤ 1.001*rate p)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x))
  linarith [le_abs_self x,abs_nonneg (T b)]

def sourceBudget (p : Parameters) := ∫ x, tilt (rate p) 0.99 x ∂p.source

theorem upper_point (hp : Policy p T h) (hd : rate p ≤ 0.0402) {B : ℝ}
    (hB : ∀ x, T x ≤ 1.041*|x|+B) {u : ℝ} (hu : 0 ≤ u) (z : ℝ) :
    Real.log (Z (p.source.map T) (u+z)) ≤
      (-0.435*rate p*u^2+0.87*rate p*u*B-0.87*rate p*u*z)+Real.log (sourceBudget p) := by
  let A := -0.435*rate p*u^2+0.87*rate p*u*B-0.87*rate p*u*z
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hp.adm.sig.aemeasurable).mpr inferInstance
  have hi : Integrable (tilt (rate p) 0.99) p.source :=
    (tilt_moments p.Vpos (by norm_num : (0.99:ℝ) < 1)).1
  have hl : Z (p.source.map T) (u+z) ≤ Real.exp A * sourceBudget p := by
    rw [Z,integral_map hp.adm.sig.aemeasurable (Wcont _).aestronglyMeasurable,
      sourceBudget,← integral_const_mul]
    apply integral_mono ((Zint _ (u+z)).comp_measurable hp.adm.sig) (hi.const_mul _)
    intro x
    change W (u+z) (T x) ≤ Real.exp A * tilt (rate p) 0.99 x
    rw [W,tilt,← Real.exp_add,Real.exp_le_exp]
    exact upper_square (rate_pos p) hd hu (hB x)
  have hn := (Zpos _ _).trans_le hl
  have h1 := Real.log_le_log (Zpos _ _) hl
  rwa [Real.log_mul (Real.exp_pos _).ne' (right_ne_zero_of_mul hn.ne'),Real.log_exp] at h1

theorem upper_average (hp : Policy p T h) (hk : p.k ≤ 0.21) (hd : rate p ≤ 0.0402) (c : ℝ) :
    ∀ᶠ u : ℝ in atTop, c + logMean (p.source.map T) u < -0.430*rate p*u^2 := by
  obtain ⟨B,hB⟩ := upper_growth hp hk hd
  have h0 := rate_pos p
  filter_upwards [eventually_ge_atTop (0:ℝ),
    quadratic_wins (show 0 < 0.005*rate p by positivity) (0.87*rate p*B)
      (Real.log (sourceBudget p)+c)] with u hu hw
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hp.adm.sig.aemeasurable).mpr inferInstance
  let a := -0.435*rate p*u^2+0.87*rate p*u*B
  have hi := centered_noise.1.const_mul (0.87*rate p*u)
  have hf := (integrable_const a).sub hi
  have hh := integral_mono (log_int (signal_moment p.source_moment.1 hp.adm).2.1 u)
    (hf.add (integrable_const (Real.log (sourceBudget p)))) (upper_point hp hd hB hu)
  simp only [Pi.add_apply,Pi.sub_apply] at hh
  erw [integral_add hf (integrable_const _),integral_sub (integrable_const _) hi,
    integral_const_mul,centered_noise.2] at hh
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,a] at hh
  unfold logMean
  linarith only [hh,hw]
end Wits.Gaussian.Remote

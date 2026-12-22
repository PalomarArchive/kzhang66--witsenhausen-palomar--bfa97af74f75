/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CentralGaussian
public import Wits.RiskJet

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Central
open Parameters
set_option maxHeartbeats 2300000
variable {h : ℝ → ℝ} {B : ℝ}
def second (h : ℝ → ℝ) (v y : ℝ) :=
  2+4*(y-v)*(v-h y)+((y-v)^2-1)*(v-h y)^2

theorem second_kernel (h : ℝ → ℝ) (v y : ℝ) :
    second h v y * gaussianPDFReal v 1 y = unitFactor * riskDD h v y := by
  rw [normalize,show W y v = W v y by unfold W;rw [sub_sq_comm]]
  unfold riskDD second
  ring

theorem second_formula (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (v : ℝ) :
    Integrable (fun z => second h v (v+z)) noise ∧
    HasDerivAt (deriv (R h)) (∫ z, second h v (v+z) ∂noise) v := by
  have hs : Measurable (second h v) := by unfold second;fun_prop
  rw [Transfer.shift_iff v hs,Transfer.shift v hs]
  simp_rw [second_kernel]
  rw [integral_const_mul]
  refine ⟨Integrable.const_mul ?_ _,risk_second hc hb hg v⟩
  apply ((riskMaj_int B v).const_mul 6).mono'
    (by apply Continuous.aestronglyMeasurable;unfold riskDD W;fun_prop)
  exact .of_forall fun y => riskDD_bound hb hg (by simp)

theorem curvature (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) {K : ℝ} (hk : 0.03992 ≤ K) (v : ℝ) :
    0 < 2*K + deriv (deriv (R h)) v + 1.4*R h v := by
  obtain ⟨hi,he⟩ := second_formula hc hb hg v
  have hr := R_integrable hc hb hg v
  have ha := (poly_moment.1.const_mul 4).sub (integrable_const 2)
  have hx := hi.add (hr.const_mul 1.4)
  have hm : (∫ z, 4*poly z - 2 ∂noise) ≤
      ∫ z, second h v (v+z)+1.4*(v-h (v+z))^2 ∂noise := by
    apply integral_mono ha hx
    intro z
    simp only [Pi.sub_apply,Pi.add_apply,second,add_sub_cancel_left]
    linarith only [minorant z (v-h (v+z))]
  rw [integral_sub (poly_moment.1.const_mul 4) (integrable_const _),integral_const_mul,
    poly_moment.2,integral_const,integral_add hi (hr.const_mul _),integral_const_mul] at hm
  norm_num at hm
  rw [he.deriv]
  change 0 < 2*K + _ + 1.4*(∫ z, (v-h (v+z))^2 ∂noise)
  linarith

end Wits.Gaussian.Central

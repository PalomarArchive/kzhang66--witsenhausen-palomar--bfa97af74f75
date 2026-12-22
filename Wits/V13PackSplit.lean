/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteLower

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

theorem combine (a b r : ℝ) (he : r^2 = a^2+b^2) :
    (noise.prod noise).map (fun z : ℝ × ℝ => a*z.1+b*z.2) =
    noise.map (fun z => r*z) := by
  apply Measure.ext_of_charFun
  funext t
  let f := fun x : ℝ => Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I)
  have hf : Continuous f := by unfold f;fun_prop
  have h1 : charFun (Measure.map (fun z : ℝ × ℝ => a*z.1+b*z.2) (noise.prod noise)) t =
      charFun noise (a*t) * charFun noise (b*t) := by
    rw [charFun_apply_real,charFun_apply_real,charFun_apply_real,
      integral_map (by fun_prop) hf.aestronglyMeasurable,← integral_prod_mul]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    dsimp only [f]
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have h2 : charFun (noise.map (fun z => r*z)) t = charFun noise (r*t) := by
    rw [charFun_apply_real,charFun_apply_real,integral_map (by fun_prop) hf.aestronglyMeasurable]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    dsimp only [f]
    push_cast
    ring_nf
  rw [h1,h2,noise,charFun_gaussianReal,charFun_gaussianReal,charFun_gaussianReal,← Complex.exp_add]
  have hr : (r:ℂ)^2 = (a:ℂ)^2+(b:ℂ)^2 := by exact_mod_cast he
  push_cast
  congr 1
  rw [mul_pow (r:ℂ),hr]
  ring
end Wits.Gaussian.V13.Fin.Pack

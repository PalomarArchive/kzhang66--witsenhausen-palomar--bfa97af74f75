/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpPolicy
public import Wits.GainWindow

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}

def loss (i : Bool) (h : ℝ → ℝ) (u v z : ℝ) :=
  if i then (h (u+z)-h (v+z))^2 else (u-v)^2
def dist2 (i : Bool) (h : ℝ → ℝ) (u v : ℝ) := ∫ z, loss i h u v z ∂noise

theorem loss_min (i : Bool) (h : ℝ → ℝ) (u v z : ℝ) :
    0 ≤ loss i h u v z ∧ loss i h u v z ≤ err h u v z := by
  unfold loss err
  split <;> exact ⟨sq_nonneg _,by linarith [sq_nonneg (u-v),sq_nonneg (h (u+z)-h (v+z))]⟩
theorem dist_min (i : Bool) (h : ℝ → ℝ) (u v : ℝ) : 0 ≤ dist2 i h u v :=
  integral_nonneg fun z => (loss_min _ _ _ _ z).1
theorem dist_self (i : Bool) (h : ℝ → ℝ) (u : ℝ) : dist2 i h u u = 0 := by
  simp [dist2,loss]
theorem dist_swap (i : Bool) (h : ℝ → ℝ) (u v : ℝ) : dist2 i h u v = dist2 i h v u := by
  exact integral_congr_ae (.of_forall fun z => by unfold loss;split <;> ring)
theorem dist_first (h : ℝ → ℝ) (u v : ℝ) : dist2 false h u v = (u-v)^2 := by
  simp [dist2,loss]

theorem dist_cont (ht : T ∈ p.canonical) (i : Bool) :
    Continuous (fun y : ℝ × ℝ => dist2 i (p.fit T) y.1 y.2) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  apply continuous_iff_continuousAt.mpr
  intro x
  let m := 2*p.σ+|x.1|+|x.2|+1
  have hm : 2*p.σ ≤ m := by unfold m;linarith [abs_nonneg x.1,abs_nonneg x.2]
  have hp := p.hs
  have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 x, |y.1| < m :=
    (continuous_fst.abs.tendsto _).eventually_lt_const (by unfold m;linarith [abs_nonneg x.2])
  have h2 : ∀ᶠ y : ℝ × ℝ in 𝓝 x, |y.2| < m :=
    (continuous_snd.abs.tendsto _).eventually_lt_const (by unfold m;linarith [abs_nonneg x.1])
  have hi : Integrable (fun z => (1+128*m^4+8*z^4)*(2*m)^2) noise :=
    ((integrable_const _).add ((Transfer.noise_int 4).const_mul 8)).mul_const _
  refine continuousAt_of_dominated
    (F := fun y : ℝ × ℝ => loss i (p.fit T) y.1 y.2) ?_ ?_ hi ?_
  · exact .of_forall fun y => (show Continuous (loss i (p.fit T) y.1 y.2) from
      by unfold loss;cases i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop).aestronglyMeasurable
  · filter_upwards [h1,h2] with y hy hz
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (loss_min ..).1]
    apply (loss_min ..).2.trans
    apply (joint_est ht hm hy.le hz.le z).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_sub y.1 y.2]) 2
  exact .of_forall fun z => by unfold loss;split <;> fun_prop

end Wits.Gaussian.Sharp

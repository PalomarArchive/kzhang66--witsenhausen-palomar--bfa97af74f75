/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpDistance

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}

def actionPart (p : Parameters) (i : Bool) (S d T h : ℝ → ℝ) :=
  if i then (∫ w, (executed S d w-executed T h w)^2 ∂p.source.prod noise)
    else (∫ x, (S x-T x)^2 ∂p.source)
def termF (i : Bool) (h T : ℝ → ℝ) (x u : ℝ) := dist2 i h u (T x)

theorem part_min (p : Parameters) (i : Bool) (S d T h : ℝ → ℝ) :
    0 ≤ actionPart p i S d T h := by
  unfold actionPart;split <;> exact integral_nonneg fun _ => sq_nonneg _
theorem part_le (p : Parameters) (i : Bool) (S d T h : ℝ → ℝ) :
    actionPart p i S d T h ≤ p.act S d T h ^2 := by
  apply And.right (a := 0 ≤ p.act S d T h)
  rw [← Real.sqrt_le_iff]
  cases i
  · exact le_max_left _ _
  exact le_max_right _ _
theorem part_pair (ha : Admissible p.source S h) (ht : Admissible p.source T h) (i : Bool) :
    Integrable (fun x => termF i h T x (S x)) p.source ∧
    (∫ x, termF i h T x (S x) ∂p.source) = actionPart p i S h T h := by
  let F := fun w : ℝ × ℝ => loss i h (S w.1) (T w.1) w.2
  have hm := ha.sig
  have hu := ht.sig
  have hd := ha.recv
  have hi : Integrable F (p.source.prod noise) := by
    apply (p.loss2_int ha ht).mono'
    · apply Measurable.aestronglyMeasurable
      unfold F loss;split <;> fun_prop
    exact .of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F w from (loss_min ..).1)]
      exact (loss_min ..).2
  refine ⟨hi.integral_prod_left,?_⟩
  cases i
  · simp [actionPart,termF,dist_first]
  exact (integral_prod F hi).symm

theorem excess_exact (ha : Admissible p.source S d) (ht : T ∈ p.canonical)
    (hs : p.obs S = p.obs T) :
    delta p S (p.fit T)+p.mse S d S (p.fit T) = delta p S d ∧
    0 ≤ delta p S (p.fit T) := by
  have hh : p.fit S = p.fit T := congrArg post (same_law ha ht.1 hs)
  rw [← hh,mse_fit ha]
  unfold delta
  exact ⟨by ring,sub_nonneg.mpr (cost_lower p.Kpos (fitted_admissible p.source_moment.1 ha))⟩

end Wits.Gaussian.Sharp

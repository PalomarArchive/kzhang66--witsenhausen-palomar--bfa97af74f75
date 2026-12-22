/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpInside

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}
open Central
variable {i : Bool} {c : jumps T} {C : Finset (jumps T)} {r e b : ℝ}
variable {η t : ℝ} {N : ℕ}

def receiverGap (S h T d : ℝ → ℝ) (w : ℝ × ℝ) :=
  (executed S h w-executed T d w)^2
theorem receiver_int (ha : Admissible p.source S d) (ht : Admissible p.source T h) :
    Integrable (receiverGap S d T h) (p.source.prod noise) := by
  have h1 := ha.sig
  have h2 := ha.recv
  have h3 := ht.sig
  have h4 := ht.recv
  refine (p.loss2_int ha ht).mono' ?_ (.of_forall fun w => ?_)
  · apply Measurable.aestronglyMeasurable;unfold receiverGap executed;fun_prop
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ receiverGap S d T h w from sq_nonneg _)]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem project_split (ha : Admissible p.source S d) (ht : T ∈ p.canonical)
    (ht0 : 0 < t) (i : Bool) :
    t*actionPart p i S d T (p.fit T) ≤
    (1+t)*(t*actionPart p i S (p.fit T) T (p.fit T)+p.mse S d S (p.fit T)) := by
  have hf := admissible_obs ha ht.1
  cases i
  · have hm : 0 ≤ p.mse S d S (p.fit T) :=
      integral_nonneg fun w => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hn := part_min p false S d T (p.fit T)
    change t*actionPart p false S d T (p.fit T) ≤
      (1+t)*(t*actionPart p false S d T (p.fit T)+p.mse S d S (p.fit T))
    exact (le_add_of_nonneg_right hm).trans (le_mul_of_one_le_left
      (add_nonneg (mul_nonneg ht0.le hn) hm) (by linarith))
  have h1 := receiver_int ha ht.1
  have h2 := receiver_int hf ht.1
  have h3 := receiver_int ha hf
  have hm : p.mse S d S (p.fit T) = ∫ w, receiverGap S d S (p.fit T) w ∂p.source.prod noise := by
    simp [mse,receiverGap,executed]
  rw [hm]
  change t*(∫ w, receiverGap S d T (p.fit T) w ∂p.source.prod noise) ≤
    (1+t)*(t*(∫ w, receiverGap S (p.fit T) T (p.fit T) w ∂p.source.prod noise)+_)
  rw [← integral_const_mul,← integral_const_mul t,← integral_add (h2.const_mul t) h3,
    ← integral_const_mul]
  apply integral_mono (h1.const_mul t) (((h2.const_mul t).add h3).const_mul (1+t))
  intro w
  dsimp only [Pi.add_apply,receiverGap]
  linarith only [sq_nonneg ((executed S d w-executed S (p.fit T) w)-
    t*(executed S (p.fit T) w-executed T (p.fit T) w))]

theorem price_actions (ht : T ∈ p.canonical) (i : Bool) (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ S d, Admissible p.source S d → p.obs S = p.obs T →
      t*actionPart p i S d T (p.fit T) ≤
        (1+t)*(delta p S d+(sharpRate p T/4+b)*t^2) := by
  have h : rate p T i ≤ sharpRate p T := by
    cases i
    · exact le_max_left _ _
    exact le_max_right _ _
  filter_upwards [price_all ht i hb,eventually_mem_nhdsWithin] with t hh ht0
  intro S d ha hs
  have ht' : 0 < t := ht0
  apply (project_split ha ht ht' i).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hh S (admissible_obs ha ht.1) hs,(excess_exact ha ht hs).1,
    mul_le_mul_of_nonneg_right h (sq_nonneg t)]

end Wits.Gaussian.Sharp

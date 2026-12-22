/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteTilt

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
def account (p : Parameters) (T h : ℝ → ℝ) (r : ℝ) (a : ℝ × ℝ) :=
  if r ≤ a.1 then row (p.k^2) (R h) a.1 (T a.1) else p.energy T h a
def award (r x : ℝ) := (Ico r (r+1)).indicator (fun _ => (1:ℝ)) x

theorem award_range (r x : ℝ) : 0 ≤ award r x ∧ award r x ≤ 1 := by
  by_cases hx : x ∈ Ico r (r+1) <;> simp [award,hx]

theorem lift_int {p : Parameters} {f : ℝ → ℝ} (hf : Integrable f p.source) :
    Integrable (fun a : ℝ × ℝ => f a.1) (p.source.prod noise) := by
  have hm : Integrable f ((p.source.prod noise).map Prod.fst) := by simpa using hf
  exact hm.comp_measurable measurable_fst

variable {p : Parameters} {T h : ℝ → ℝ}

theorem account_int (hp : Policy p T h) (r : ℝ) :
    Integrable (account p T h r) (p.source.prod noise) ∧
    (∫ a, account p T h r a ∂p.source.prod noise) = p.optimum := by
  have hi : Integrable (fun x => row (p.k^2) (R h) x (T x)) p.source :=
    (hp.adm.effort.const_mul _).add hp.adm.est.integral_prod_left
  have hA : Integrable (account p T h r) (p.source.prod noise) := by
    have hm : MeasurableSet {a : ℝ × ℝ | r ≤ a.1} := measurableSet_le measurable_const measurable_fst
    classical
    have hi' := Integrable.piecewise hm.nullMeasurableSet (lift_int hi).integrableOn (p.energy_integral hp.adm).1.integrableOn
    apply hi'.congr
    filter_upwards with a
    by_cases ha : r ≤ a.1 <;> simp [Set.piecewise,account,ha]
  refine ⟨hA,?_⟩
  rw [integral_prod _ hA,← hp.best,cost,J_row hp.adm]
  apply integral_congr_ae
  filter_upwards [hp.adm.est.prod_right_ae] with x hx
  by_cases hr : r ≤ x
  · simp [account,hr]
  simp only [account,if_neg hr,energy]
  rw [integral_add (integrable_const _) hx]
  simp [row,R,noise,squareErr]

theorem replace_test (hp : Policy p T h) {r : ℝ} {U g : ℝ → ℝ} (hu : Measurable U) (hg : Measurable g)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f (p.source.prod noise))
    (hle : ∀ a, p.energy U g a + award r a.1 ≤ account p T h r a + f a) :
    p.source.real (Ico r (r+1)) ≤ ∫ a, f a ∂p.source.prod noise := by
  obtain ⟨ha,he⟩ := account_int hp r
  have hi : Integrable (award r) p.source := (integrable_const _).indicator measurableSet_Ico
  have hb := lift_int hi
  have en : Integrable (p.energy U g) (p.source.prod noise) := by
    refine (ha.add hf).mono' ?_ (.of_forall fun a => ?_)
    · apply Measurable.aestronglyMeasurable
      unfold energy squareErr;fun_prop
    rw [Real.norm_eq_abs,abs_of_nonneg (p.energy_nn _ _ _)]
    exact (le_add_of_nonneg_right (award_range r a.1).1).trans (hle a)
  have hu' := p.finite_energy_admissible hu hg en
  have hcomp := integral_mono (en.add hb) (ha.add hf) hle
  simp only [Pi.add_apply,integral_add en hb,integral_add ha hf,he,(p.energy_integral hu').2] at hcomp
  have hh : (∫ a : ℝ × ℝ, award r a.1 ∂p.source.prod noise) = p.source.real (Ico r (r+1)) := by
    rw [integral_prod _ hb]
    simp [award]
  rw [hh] at hcomp
  have ht : p.optimum ≤ p.cost U g := cost_lower p.Kpos hu'
  linarith
end Wits.Gaussian.Remote

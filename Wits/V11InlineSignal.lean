/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11InlineDensity
public import Wits.Compactness
public import Wits.Optimality

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Inline
open Transfer
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → ℝ}

def pS (μ : Measure Ω) (S : Ω → ℝ) (y : ℝ) :=
  ∫ x, gaussianPDFReal 0 1 (y-S x) ∂μ
def hS (μ : Measure Ω) (S : Ω → ℝ) (y : ℝ) :=
  (∫ x, S x * gaussianPDFReal 0 1 (y-S x) ∂μ) / pS μ S y

omit [MeasurableSpace Ω] in
theorem kernel_identity (y : ℝ) :
    (fun x => gaussianPDFReal 0 1 (y-S x)) = kern S y := by
  funext x
  rw [kern,normalize,normalize]
  simp only [W,zero_sub,neg_sq,sub_sq_comm y]

theorem pS_eq (hs : Measurable S) : pS μ S = density (μ.map S) := by
  funext y
  rw [pS,kernel_identity,Swap.density_map μ hs]
  rfl

theorem hS_eq (hs : Measurable S) : hS μ S = post (μ.map S) := by
  funext y
  have e (x : Ω) : gaussianPDFReal 0 1 (y-S x) = kern S y x := congrFun (kernel_identity y) x
  unfold hS
  simp_rw [e]
  rw [Swap.first_map μ hs y,pS_eq μ hs,Swap.density_map μ hs,
    mul_div_cancel_right₀ _ (Swap.positive μ hs y).ne']

theorem observation_integral (hs : Measurable S) (hg : Measurable g)
    (hi : Integrable (fun w => g (S w.1+w.2)) (μ.prod noise)) :
    (∫ w, g (S w.1+w.2) ∂μ.prod noise) = ∫ y, g y * pS μ S y := by
  simp_rw [pS_eq μ hs,Swap.density_map μ hs]
  exact obs_eq hs hg hi

theorem screenshot (hs : Measurable S) (y : ℝ) :
    0 < pS μ S y ∧ AnalyticAt ℝ (pS μ S) y ∧
    HasDerivAt (pS μ S) ((hS μ S y-y)*pS μ S y) y ∧
    hS μ S y = y + deriv (pS μ S) y / pS μ S y ∧
    hS μ S y = y + deriv (fun z => Real.log (pS μ S z)) y ∧
    AnalyticAt ℝ (hS μ S) y := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ := μ) hs.aemeasurable).mpr inferInstance
  rw [pS_eq μ hs,hS_eq μ hs]
  exact ⟨observation_positive _ _,observation_analytic _ _,observation_derivative _ _,
    receiver_quotient _ _,receiver_log_derivative _ _,receiver_analytic _ _⟩

theorem analytic_best_response {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hx : Integrable (fun x => x^2) ν) (ha : Admissible ν T h) (K : ℝ) :
    Admissible ν T (hS ν T) ∧ (∀ y, AnalyticAt ℝ (hS ν T) y) ∧
    J ν K T h = J ν K T (hS ν T) + ∫ y, |h y - hS ν T y|^2 * pS ν T y ∧
    J ν K T (hS ν T) ≤ J ν K T h ∧
    (J ν K T h = J ν K T (hS ν T) ↔ h =ᵐ[volume] hS ν T) := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ := ν) ha.sig.aemeasurable).mpr inferInstance
  simp_rw [sq_abs,hS_eq ν ha.sig,pS_eq ν ha.sig]
  exact ⟨fitted_admissible hx ha,receiver_analytic _,projection_formula hx ha K,refit hx ha K,
    refit_eq hx ha K⟩

theorem controller_identity (p : Parameters) (ht : Measurable T) (y : ℝ) :
    0 < p.obs T y ∧ AnalyticAt ℝ (p.obs T) y ∧ AnalyticAt ℝ (p.fit T) y ∧
    deriv (p.obs T) y = (p.fit T y-y)*p.obs T y ∧
    p.fit T y = y + deriv (fun z => Real.log (p.obs T z)) y := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ := p.source) ht.aemeasurable).mpr inferInstance
  unfold Parameters.obs fit
  exact ⟨observation_positive _ _,observation_analytic _ _,receiver_analytic _ _,
    (observation_derivative _ _).deriv,receiver_log_derivative _ _⟩
end Inline

end Wits.Gaussian.V11

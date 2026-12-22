/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Rows

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

theorem moving3 {d : ℕ → ℝ → ℝ} (hc : ∀ n, Continuous (d n))
    (hh : Continuous h) (hb : 0 ≤ b) (hg : ∀ n y, |d n y| ≤ 2*|y|+b)
    (hhg : ∀ y, |h y| ≤ 2*|y|+b)
    (he : ∀ y, Tendsto (fun n => d n y) atTop (𝓝 (h y))) :
    moving (fun n => deriv (deriv (deriv (R (d n))))) (deriv (deriv (deriv (R h)))) := by
  have h0 {a : ℝ → ℝ} (ha : Continuous a) (hz : ∀ y, |a y| ≤ 2*|y|+b) :
      deriv (deriv (deriv (R a))) = jet riskDDD a := funext fun v => (risk_third ha hb hz v).deriv
  simp_rw [fun n => h0 (hc n) (hg n),h0 hh hhg]
  intro k s t hk hs
  refine moving_jet riskDDD hc he ?_ ?_ ?_ hk hs
  · intro a ha w
    unfold riskDDD W
    fun_prop
  · intro a y u v h1 h2
    have h3 : Continuous (fun z : ℝ × ℝ => riskDDD (fun _ => z.1) z.2 y) := by
      unfold riskDDD W
      fun_prop
    have h4 := (h3.tendsto (h y,v)).comp (h1.prodMk_nhds h2)
    simp only [Function.comp_def,riskDDD] at h4 ⊢
    exact h4
  · exact fun v => ⟨_,(riskMaj_int b v).const_mul 30,fun n _ _ hw => third_bound hb (hg n) hw⟩

end Wits.Gaussian.V11

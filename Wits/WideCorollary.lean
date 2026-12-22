/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideWeak
public import Wits.WideScaling

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}

theorem coordinate_change (hs : Measurable S) (a : ℝ) (p : Parameters) (hf : Continuous F) :
    (∫ x, F (x/p.σ,(S x-x)/a) ∂p.source) = expect (move p S a) F := by
  have hm : Measurable (fun x => F (x/p.σ,(S x-x)/a)) :=
    hf.measurable.comp ((measurable_id.div_const _).prodMk ((hs.sub measurable_id).div_const _))
  rw [← rescaled p,integral_map (show Measurable (fun z : ℝ => p.σ*z) from measurable_const.mul measurable_id).aemeasurable
    hm.aestronglyMeasurable]
  unfold expect move
  simp_rw [mul_div_cancel_left₀ _ p.hs.ne']

/- Corollary 3.4 in the bounded-continuous-test definition of weak convergence.
   The source and both controls can vary with n. The limit measure is
   Gaussian(0,1) × Lebesgue conditioned on [-2,2]. -/
theorem corollary_3_4 (hp : broad P)
    (ha : ∀ n, Admissible (P n).source (U n) (H n))
    (hj : Tendsto (fun n => (P n).cost (U n) (H n) /
      ((P n).k^2*Real.log (1/(P n).k))) atTop (𝓝 (4/3))) :
    ∀ f : ℝ × ℝ → ℝ, Continuous f → (∃ C, ∀ q, |f q| ≤ C) →
      Tendsto (fun n => ∫ x, f (x/(P n).σ,(U n x-x)/√(Real.log (1/(P n).k))) ∂(P n).source)
        atTop (𝓝 (∫ q, f q ∂noise.prod unif)) := by
  have hc : Competitive P (fun n => root (P n)) U H := by
    refine ⟨regime hp,ha,upper_of_tendsto (hj.congr' ?_)⟩
    filter_upwards [(log_grows hp).eventually (eventually_ge_atTop 0)] with n hn
    simp only [amount,root,Real.sq_sqrt hn]
  rintro f hf ⟨C,hC⟩
  apply (weak hc hf hC).congr'
  filter_upwards with n
  exact (coordinate_change (ha n).sig _ _ hf).symm
end Wits.Gaussian.Wide

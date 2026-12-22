/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14SharpUpper

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Central Fine Function V13.Inverse V13.Refit
variable {p : Parameters} {a b l t v x y q ε c d z r w N : ℝ} {S T P : ℝ → ℝ}
variable {n i j m : ℕ} {C D : Finset ℝ}
open V13.Design
theorem theorem_5_4 (p : Parameters) :
    ∃ T ∈ p.canonical, IsLeast (Mesh.massW p '' p.canonical) (Mesh.massW p T) ∧
      Tendsto (scaledValue p freeDesign) atTop (𝓝 (Mesh.massW p T ^5 / 720)) ∧
      Tendsto (scaledValue p Monotone) atTop (𝓝 (Mesh.massW p T ^5 / 720)) ∧
      (0 < Mesh.massW p T ^5 / 720 ↔ ¬ affineOptimum p) ∧
      ∀ (M : ℕ → ℕ) (U H : ℕ → ℝ → ℝ) (D : ℕ → Finset ℝ) (S : ℝ → ℝ),
        (∀ n, Admissible p.source (U n) (H n)) → Tendsto M atTop atTop →
        (∀ᶠ n in atTop, affineAway (U n) (D n) ∧ (D n).card < M n) →
        MemLp S 2 p.source →
        Tendsto (fun n => ∫ x, (U n x - S x)^2 ∂p.source) atTop (𝓝 0) →
        Tendsto (fun n => (M n:ℝ)^4 * (p.cost (U n) (H n) -
          affValue p freeDesign (M n))) atTop (𝓝 0) →
        ∃ V ∈ p.canonical, S =ᵐ[p.source] V ∧ Mesh.massW p V = Mesh.massW p T ∧
          (0 < Mesh.massW p V → ∀ I : Set ℝ, OrdConnected I →
            Tendsto (fun n => cutShare (M n) (D n) I) atTop
              (𝓝 ((∫ x in I, Mesh.weight p V x) / Mesh.massW p V))) :=
  theorem_5_4_from_upper (upper_design p)

end Wits.Gaussian.V14

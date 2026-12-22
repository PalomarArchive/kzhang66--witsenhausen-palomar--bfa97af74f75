/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14AffineSelection

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search V13.Design
variable {p : Parameters} {T S H : ℝ → ℝ} {K : Set ℝ}
variable {a b t w ε δ : ℝ} {C : Finset ℝ}
variable {α x : ℝ} {I : Set ℝ}
open V13.Design.Mesh
variable {U Hs : ℕ → ℝ → ℝ} {D : ℕ → Finset ℝ} {F : ℝ → ℝ}
variable {M : ℕ → ℕ} {B z : ℝ}
variable {m : ℕ} {P : (ℝ → ℝ) → Prop}

def affineOptimum (p : Parameters) :=
  ∃ (u v : ℝ) (h : ℝ → ℝ), Admissible p.source (fun x => u+v*x) h ∧
    p.cost (fun x => u+v*x) h = p.optimum

theorem affine_optimum_iff (p : Parameters) :
    affineOptimum p ↔ ∃ S ∈ p.canonical, ∃ u v : ℝ, ∀ x, S x = u+v*x := by
  constructor
  · rintro ⟨u,v,h,ha,ho⟩
    obtain ⟨r,hr,he⟩ := p.exact_optimal_rep ha ho
    refine ⟨p.T r,(p.in_canonical hr).1,u,v,p.affine_identity (l := 0) (u := 1)
      (by norm_num) ?_⟩
    filter_upwards [he.1] with x hx
    exact fun _ => hx.symm
  · rintro ⟨S,hs,u,v,he⟩
    rw [funext he] at hs
    exact ⟨u,v,_,hs.1,hs.2.1⟩

theorem theorem_5_4_from_upper (hu : upperDesign p) :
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
              (𝓝 ((∫ x in I, Mesh.weight p V x) / Mesh.massW p V))) := by
  obtain ⟨T,ht⟩ := attain_mass hu any_design
  refine ⟨T,ht.1,W_is_least ht,value_limit hu any_design ht,
    value_limit hu (fun S h => h) ht,?_,?_⟩
  · rw [affine_optimum_iff]
    exact affine_positive ht (hu T ht.1).1
  intro M U H D S ha hm hd hv hs he
  obtain ⟨V,hV,he',hm',hh⟩ := select_knots hu ht ha hm hd hv hs he
  exact ⟨V,hV.1,he',hm',hh⟩

end Wits.Gaussian.V14

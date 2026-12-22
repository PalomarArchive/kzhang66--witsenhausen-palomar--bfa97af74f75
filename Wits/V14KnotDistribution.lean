/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14KnotContact
public import Wits.V11Separation
public import Wits.FineLimit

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
open scoped Classical
variable {J : Set ℝ} {c d q : ℝ}

theorem PieceSequence.knot_cluster (s : PieceSequence p T U Hs D)
    (hm : Tendsto M atTop atTop) (hd : ∀ᶠ n in atTop, (D n).card ≤ M n)
    (hi : Integrable (Mesh.weight p T)) (hp : 0 < Mesh.massW p T)
    (he : Tendsto (scale p M U Hs) atTop (𝓝 (Mesh.massW p T ^5 / 720)))
    (hI : MeasurableSet I) (hf : (frontier I).Finite)
    (hq : Tendsto (fun n => cutShare (M n) (D n) I) atTop (𝓝 q)) :
    q = (∫ x in I, Mesh.weight p T x) / Mesh.massW p T := by
  apply contact_fifth hp
  intro c hc
  have h : Mesh.massW p T - (∫ x in I, Mesh.weight p T x) =
      ∫ x in Iᶜ, Mesh.weight p T x :=
    sub_eq_of_eq_add' (integral_add_compl hI hi).symm
  rw [h]
  have hf' : (frontier Iᶜ).Finite := by rwa [frontier_compl]
  have h1 := ((tile_exhaust s.opt hi hI hf).const_mul (5*c^4)).sub_const (4*c^5*q)
  have h2 := ((tile_exhaust s.opt hi hI.compl hf').const_mul
    (5*(Mesh.massW p T)^4)).sub_const (4*(Mesh.massW p T)^5*(1-q))
  apply le_of_tendsto (h1.add h2)
  exact .of_forall fun j => s.unscaled_tile hm hd hI j hc hp he hq

theorem PieceSequence.restrict (s : PieceSequence p T U Hs D) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) : PieceSequence p T (U ∘ k) (Hs ∘ k) (D ∘ k) := by
  refine ⟨s.opt,hk.eventually s.off,fun n => s.gap (k n),?_⟩
  intro I hc hn hh hi hb ε he
  obtain ⟨δ,hδ,hd⟩ := s.bound I hc hn hh hi hb ε he
  exact ⟨δ,hδ,hk.eventually hd⟩

theorem PieceSequence.knot_distribution (s : PieceSequence p T U Hs D)
    (hm : Tendsto M atTop atTop) (hd : ∀ n, (D n).card ≤ M n)
    (hi : Integrable (Mesh.weight p T)) (hp : 0 < Mesh.massW p T)
    (he : Tendsto (scale p M U Hs) atTop (𝓝 (Mesh.massW p T ^5 / 720)))
    (hI : OrdConnected I) :
    Tendsto (fun n => cutShare (M n) (D n) I) atTop
      (𝓝 ((∫ x in I, Mesh.weight p T x) / Mesh.massW p T)) := by
  apply cluster_unique (fun n => share_in_unit (hd n) _)
  intro k hk q hq
  exact (s.restrict hk).knot_cluster (hm.comp hk) (.of_forall fun n => hd (k n))
    hi hp (he.comp hk) hI.measurableSet (finite_boundary hI) hq

end Wits.Gaussian.V14

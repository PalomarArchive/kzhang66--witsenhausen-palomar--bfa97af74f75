/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14PieceExtract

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

theorem every_further {u : ℕ → ℝ} {z : ℝ}
    (h : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      ∃ l : ℕ → ℕ, Tendsto (u ∘ k ∘ l) atTop (𝓝 z)) :
    Tendsto u atTop (𝓝 z) := by
  apply tendsto_def.mpr
  intro s hs
  by_contra hn
  have hf : ∃ᶠ n in atTop, u n ∉ s := not_eventually.mp hn
  have h1 (n : ℕ) := (hf.and_eventually (eventually_ge_atTop n)).exists
  choose k hk hk' using h1
  obtain ⟨l,hl⟩ := h k (tendsto_atTop_mono hk' tendsto_id)
  obtain ⟨n,hn⟩ := (hl.eventually hs).exists
  exact hk (l n) hn

theorem means_knots (ha : ∀ n, Admissible p.source (U n) (Hs n))
    (hm : Tendsto M atTop atTop)
    (hd : ∀ᶠ n in atTop, affineAway (U n) (D n) ∧ (D n).card ≤ M n)
    (ht : T ∈ p.canonical) (hp : 0 < Mesh.massW p T)
    (hv : MemLp S 2 p.source) (hv' : S =ᵐ[p.source] T)
    (hs : Tendsto (fun n => ∫ x, (U n x - S x)^2 ∂p.source) atTop (𝓝 0))
    (he : Tendsto (scale p M U Hs) atTop (𝓝 (coeff p T))) (hI : OrdConnected I) :
    Tendsto (fun n => cutShare (M n) (D n) I) atTop
      (𝓝 ((∫ x in I, Mesh.weight p T x) / Mesh.massW p T)) := by
  have hb : ∀ᶠ n in atTop, scale p M U Hs n ≤ coeff p T + 1 :=
    (he.eventually_lt_const (lt_add_one _)).mono fun _ hh => hh.le
  apply every_further
  intro k hk
  obtain ⟨l,V,hl,hu,hv0,hi,_⟩ := extract_pieces (U := U ∘ k) (Hs := Hs ∘ k) (D := D ∘ k)
    (fun n => ha _) (hm.comp hk) (hk.eventually hd) (hk.eventually hb)
  have hw := hk.comp hl.tendsto_atTop
  have heq := coincide_mean ha hw hv hs hv0
  have hTV := canonical_ae ht hu.opt (hv'.symm.trans heq)
  subst V
  refine ⟨l,?_⟩
  let R := k ∘ l
  have hdc : ∀ᶠ n in atTop, (D (R n)).card ≤ M (R n) :=
    (hw.eventually hd).mono fun _ hh => hh.2
  let u := fun n => cutShare (M (R n)) (D (R n)) I
  obtain ⟨N,hN⟩ := eventually_atTop.1 hdc
  let j := fun n => n+N
  have hj : Tendsto j atTop atTop := tendsto_add_atTop_nat N
  have hr : Tendsto (u ∘ j) atTop (𝓝 ((∫ x in I, Mesh.weight p T x) / Mesh.massW p T)) :=
    (hu.restrict hj).knot_distribution (hm.comp (hw.comp hj))
      (fun n => hN (n+N) (Nat.le_add_left _ _)) hi hp (he.comp (hw.comp hj)) hI
  exact (tendsto_add_atTop_iff_nat N).mp hr

end Wits.Gaussian.V14

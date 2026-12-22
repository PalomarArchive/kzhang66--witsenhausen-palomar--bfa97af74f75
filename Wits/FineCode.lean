/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineLiminf

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {C d f W e : ℝ} {I J : Set ℝ} {M : ℕ}

def Code (p : Parameters) (T : ℝ → ℝ) (I : Set ℝ) (N : ℕ) (B : ℝ) :=
  ∃ U : ℝ → ℝ, Measurable U ∧ (range U).Finite ∧
  (∃ A : Finset ℝ, A.card ≤ N ∧ ∀ x ∈ I, U x ∈ A) ∧
  (∫ x in I, Gain.charge p T x (U x)) ≤ B

theorem admissible_range (ht : T ∈ p.canonical) (hs : Measurable S) (hf : (range S).Finite) :
    Admissible p.source S (p.fit T) := by
  obtain ⟨B,hB⟩ := (hf.image (fun x : ℝ => |x|)).bddAbove
  have hb (x) : |S x| ≤ B := hB (mem_image_of_mem _ (mem_range_self _))
  have hσ := p.hs
  apply p.growth_admissible hs ht.1.recv (by positivity : 0 ≤ |B|+2*p.σ)
  · intro x;linarith [hb x,abs_nonneg x,le_abs_self B]
  intro y;linarith [(Remote.canonical_policy ht).recv y,abs_nonneg B]

theorem charge_integrable (ht : T ∈ p.canonical) (hs : Measurable S) (hf : (range S).Finite) :
    Integrable (fun x => Gain.charge p T x (S x)) := by
  have hi := row_int (admissible_range ht hs hf) (p.k^2)
  have hi' := row_int ht.1 (p.k^2)
  exact (Gain.to_density (p := p) (hi.sub hi')).1

theorem Code.mono (h : Code p T I N B) (hn : N ≤ M) (hb : B ≤ C) : Code p T I M C := by
  obtain ⟨U,hm,hf,⟨A,hA,ha⟩,hu⟩ := h
  exact ⟨U,hm,hf,⟨A,hA.trans hn,ha⟩,hu.trans hb⟩
theorem Code.empty (p : Parameters) (T : ℝ → ℝ) : Code p T ∅ 0 0 := by
  refine ⟨fun _ => 0,measurable_const,finite_range_const,⟨∅,le_rfl,?_⟩,?_⟩ <;> simp
theorem Code.single (v : ℝ) (h : (∫ x in I, Gain.charge p T x v) ≤ B) :
    Code p T I 1 B :=
  ⟨fun _ => v,measurable_const,finite_range_const,⟨{v},by simp,fun _ _ => by simp⟩,h⟩

theorem Code.combine (h : Code p T I N B) (h' : Code p T J M C) (ht : T ∈ p.canonical)
    (hi : MeasurableSet I) (hj : MeasurableSet J) (hd : Disjoint I J) :
    Code p T (I ∪ J) (N+M) (B+C) := by
  classical
  obtain ⟨U,hu,hf,⟨A,hA,ha⟩,hc⟩ := h
  obtain ⟨V,hv,hg,⟨F,hF,hb⟩,hc'⟩ := h'
  let Z := I.piecewise U V
  have hm : Measurable Z := hu.piecewise hi hv
  have hz : (range Z).Finite := by
    apply (hf.union hg).subset
    rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ I
    · rw [show Z x = U x from piecewise_eq_of_mem _ _ _ hx]
      exact Or.inl (mem_range_self _)
    rw [show Z x = V x from piecewise_eq_of_notMem _ _ _ hx]
    exact Or.inr (mem_range_self _)
  refine ⟨Z,hm,hz,⟨A ∪ F,(Finset.card_union_le _ _).trans (Nat.add_le_add hA hF),?_⟩,?_⟩
  · rintro x (hx|hx)
    · simpa only [Z,piecewise_eq_of_mem _ _ _ hx] using Finset.mem_union.mpr
        (Or.inl (ha x hx) : U x ∈ A ∨ U x ∈ F)
    simp only [Z,piecewise_eq_of_notMem _ _ _ (disjoint_right.mp hd hx)]
    exact Finset.mem_union_right _ (hb _ hx)
  have hh := charge_integrable ht hm hz
  rw [setIntegral_union hd hj hh.integrableOn hh.integrableOn]
  apply add_le_add
  · apply le_trans _ hc
    apply le_of_eq
    apply setIntegral_congr_fun hi
    intro x hx
    simp [Z,hx]
  apply le_trans _ hc'
  apply le_of_eq
  apply setIntegral_congr_fun hj
  intro x hx
  simp [Z,disjoint_right.mp hd hx]

end Wits.Gaussian.Fine

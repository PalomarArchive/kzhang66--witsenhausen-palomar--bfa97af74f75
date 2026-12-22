/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14KnotDistribution
public import Wits.V14FlatRegular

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

def coeff (p : Parameters) (T : ℝ → ℝ) := Mesh.massW p T ^5 / 720

theorem extract_pieces (ha : ∀ n, Admissible p.source (U n) (Hs n))
    (hm : Tendsto M atTop atTop)
    (hd : ∀ᶠ n in atTop, affineAway (U n) (D n) ∧ (D n).card ≤ M n)
    (h : ∀ᶠ n in atTop, scale p M U Hs n ≤ B) :
    ∃ (k : ℕ → ℕ) (T : ℝ → ℝ), StrictMono k ∧
      PieceSequence p T (U ∘ k) (Hs ∘ k) (D ∘ k) ∧
      (∀ᵐ x ∂p.source, Tendsto (fun n => U (k n) x) atTop (𝓝 (T x))) ∧
      Integrable (Mesh.weight p T) ∧
      ∀ z < coeff p T, ∀ᶠ n in atTop, z < scale p M U Hs (k n) := by
  have hl : Tendsto (fun n => (M n:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hm)
  have hj := Gain.close_optimum ha hl h
  obtain ⟨k,T,hk,ht,hu,hg,hb⟩ := lower_cells ha hj
  have hd' := hk.tendsto_atTop.eventually hd
  have s : PieceSequence p T (U ∘ k) (Hs ∘ k) (D ∘ k) :=
    ⟨ht,hd'.mono (fun _ h' => h'.1),hg,hb⟩
  have hc : ∀ᶠ n in atTop, ((D ∘ k) n).card ≤ M (k n) := hd'.mono fun _ h' => h'.2
  have hi := s.integrable (hm.comp hk.tendsto_atTop) hc (hk.tendsto_atTop.eventually h)
  exact ⟨k,T,hk,s,hu,hi,fun _ hz => s.global_lower (hm.comp hk.tendsto_atTop) hc hi hz⟩

theorem coincide_mean {k : ℕ → ℕ} (ha : ∀ n, Admissible p.source (U n) (Hs n))
    (hk : Tendsto k atTop atTop) (hv : MemLp S 2 p.source)
    (hs : Tendsto (fun n => ∫ x, (U n x - S x)^2 ∂p.source) atTop (𝓝 0))
    (ht : ∀ᵐ x ∂p.source, Tendsto (fun n => U (k n) x) atTop (𝓝 (T x))) :
    S =ᵐ[p.source] T := by
  have hi (n) : Integrable (fun x => (U (k n) x - S x)^2) p.source := by
    have hf : MemLp (U (k n)) 2 p.source :=
      (memLp_two_iff_integrable_sq (ha _).sig.aestronglyMeasurable).mpr
        (signal_moment p.source_moment.1 (ha _)).1
    exact (memLp_two_iff_integrable_sq (hf.sub hv).aestronglyMeasurable).mp (hf.sub hv)
  obtain ⟨i,hi',hh⟩ := loss_subseq hi (fun _ _ => sq_nonneg _) (hs.comp hk)
  filter_upwards [ht,hh] with x hx hx'
  have h0 := tendsto_nhds_unique (((hx.comp hi'.tendsto_atTop).sub_const (S x)).pow 2) hx'
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h0)).symm

theorem canonical_ae (hs : S ∈ p.canonical) (ht : T ∈ p.canonical)
    (he : S =ᵐ[p.source] T) : S = T := by
  apply V11.canonical_equal hs ht
  intro A _
  unfold V11.coord
  apply integral_congr_ae
  filter_upwards [he] with x hx
  simp only [hx]

end Wits.Gaussian.V14

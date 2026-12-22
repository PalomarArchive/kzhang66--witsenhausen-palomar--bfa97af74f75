/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14ScaledPiece
public import Wits.V14WeightIntegral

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

theorem PieceSequence.integrable (s : PieceSequence p T U Hs D)
    (hm : Tendsto M atTop atTop) (hd : ∀ᶠ n in atTop, (D n).card ≤ M n)
    (h : ∀ᶠ n in atTop, scale p M U Hs n ≤ B) : Integrable (Mesh.weight p T) := by
  apply weight_integrable_of (B := max 1 (720*B)) s.opt
  intro j
  by_contra! hneg
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hneg
  let y := ∫ x in bendCore T j, Mesh.weight p T x
  have h3 : y ≤ y^5 := by
    simpa using pow_le_pow_right₀ h1.le (by decide : 1 ≤ 5)
  have hf : B < y^5/720 := (lt_div_iff₀ (by norm_num : (0:ℝ)<720)).mpr
    (by rw [mul_comm];exact h2.trans_le h3)
  obtain ⟨n,hn,h'⟩ := ((s.scaled_compact hm hd (bendCore_compact _ j)
    (bendCore_curved _ j) hf).and h).exists
  exact (not_le.mpr hn) h'

theorem PieceSequence.global_lower (s : PieceSequence p T U Hs D)
    (hm : Tendsto M atTop atTop) (hd : ∀ᶠ n in atTop, (D n).card ≤ M n)
    (hi : Integrable (Mesh.weight p T)) (hz : z < Mesh.massW p T ^5 / 720) :
    ∀ᶠ n in atTop, z < scale p M U Hs n := by
  have hw := ((weight_exhaust s.opt hi).pow 5).div_const (720:ℝ)
  obtain ⟨j,hj⟩ := (hw.eventually (lt_mem_nhds hz)).exists
  exact s.scaled_compact hm hd (bendCore_compact _ j) (bendCore_curved _ j) hj

theorem adapting_lower (ha : ∀ n, Admissible p.source (U n) (Hs n))
    (hd : ∀ᶠ n in atTop, affineAway (U n) (D n) ∧ (D n).card ≤ n)
    (h : ∀ᶠ n : ℕ in atTop, (n:ℝ)^4*(p.cost (U n) (Hs n) - p.optimum) ≤ B) :
    ∃ (k : ℕ → ℕ) (T : ℝ → ℝ), StrictMono k ∧ T ∈ p.canonical ∧
      (∀ᵐ x ∂p.source, Tendsto (fun n => U (k n) x) atTop (𝓝 (T x))) ∧
      Integrable (Mesh.weight p T) ∧
      ∀ z < Mesh.massW p T ^5 / 720, ∀ᶠ n in atTop,
        z < (k n:ℝ)^4 * (p.cost (U (k n)) (Hs (k n)) - p.optimum) := by
  obtain ⟨k,T,hk,ht,hu,hg,hb⟩ := lower_cells ha (fourth_excess_limit ha h)
  have hd' := hk.tendsto_atTop.eventually hd
  have s : PieceSequence p T (U ∘ k) (Hs ∘ k) (D ∘ k) :=
    ⟨ht,hd'.mono (fun _ h' => h'.1),hg,hb⟩
  have hc : ∀ᶠ n in atTop, ((D ∘ k) n).card ≤ k n := hd'.mono fun _ h' => h'.2
  have hi := s.integrable hk.tendsto_atTop hc (hk.tendsto_atTop.eventually h)
  exact ⟨k,T,hk,ht,hu,hi,fun _ hz => s.global_lower hk.tendsto_atTop hc hi hz⟩

end Wits.Gaussian.V14

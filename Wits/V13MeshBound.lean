/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13MeshFit

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}
open Knots Knots.Algo Oracle
variable {a : Plant} {q : ℕ} {x y u v l r M z : ℝ} {A B : ℝ → ℝ}
open TableBound
variable {L : ℚ} {x' y' u' v' : ℝ}

variable {X : ℕ → ℚ} {F : Offers} {b : ℕ} {e : ℚ}

inductive Benchmark (p : Parameters) (A : ℝ → ℝ) (X : ℕ → ℚ) (F : Offers) (b : ℕ)
    (e : ℚ) : ℕ → ℕ → ℝ → Prop where
 | start : Benchmark p A X F b e 0 0 0
 | add {i j s : ℕ} {u w : ℝ} : Benchmark p A X F b e s i u → i ≤ j →
     (∃ l ≤ b, trueCost p A X F i j l ≤ w+e) →
     Benchmark p A X F b e (s+1) j (u+w)

theorem compare_benchmark (h : Matches a p) (q : ℕ) (hx : Monotone X) (he : 0 < e)
    (hb : Benchmark p ((output h).U q) X F b e s j u) :
    ∃ R, Chain s j R ∧ (↑(total (α := ℚ) (tableM a q X F e b) R):ℝ) ≤ u+s*((e:ℝ)+e) := by
  induction hb with
  | start => exact ⟨[],.start,by simp [total]⟩
  | @add i j s u w _ hij h₁ ih =>
    obtain ⟨l,hl,hg⟩ := h₁
    obtain ⟨R,hr,ht⟩ := ih
    have hc := ((winners h q hx F he b hij).2.2 l hl).trans (add_le_add hg (le_refl _))
    refine ⟨(i,j)::R,.add hr hij,?_⟩
    rw [total_step]
    push_cast
    linarith only [ht,hc]

noncomputable def paid (h : Matches a p) (q : ℕ) (X : ℕ → ℚ) (F : Offers)
    (e : ℚ) (b i j : ℕ) :=
  trueCost p ((output h).U q) X F i j (winner a q X F e b i j)

theorem within_budget (h : Matches a p) (q : ℕ) (hx : Monotone X) (he : 0 < e)
    (hm : 3 ≤ m) (he' : (e:ℝ) = 1/(m:ℝ)^6/(4*m))
    (hb : Benchmark p ((output h).U q) X F b e (m-2) N u) :
    let c := tableM a q X F e b
    let R := (solve c N (m-3)).2
    Chain (m-2) N R ∧ R.length = m-2 ∧ total (paid h q X F e b) R < u+1/(m:ℝ)^6 := by
  intro c R
  have heq : m-2 = (m-3)+1 := by omega
  obtain ⟨Q,hq,h₁⟩ := compare_benchmark h q hx he hb
  rw [heq] at hq
  obtain ⟨hs,hc,hw⟩ := backtrack c N (m-3)
  rw [hc] at hw
  have hh : ∀ x y, x ≤ y → y ≤ N → paid h q X F e b x y ≤ (c x y:ℝ) + e :=
    fun _ _ hxy _ => (winners h q hx F he b hxy).2.1
  have hl := add_up hs hh
  rw [total_cast] at hl
  have hu := (Rat.cast_le (K := ℝ) |>.mpr (hw Q hq)).trans h₁
  rw [heq] at hu
  push_cast at hl hu
  have ht : Chain (m-2) N R := heq.symm ▸ hs
  refine ⟨ht,chain_length ht,m_budget hm he' ?_⟩
  change total (paid h q X F e b) (solve c N (m-3)).2 ≤ _
  linarith only [hl,hu]

end Wits.Gaussian.V13.Design.Mesh

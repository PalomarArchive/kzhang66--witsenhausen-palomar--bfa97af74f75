/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11SpikeRadius

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace Spike
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S H G : ℝ → ℝ} {E : ℕ → Set ℝ} {s v w d L : ℝ}
theorem gap_estimate {P Q : ℝ → ℝ} {r : ℝ}
    (hb : ∀ v, v = s+d ∨ v = s-d ∨ v = s → |P v - c - Q v| ≤ r) :
    |gap P s d - gap Q s d| ≤ 4*r := by
  have h1 := abs_le.mp (hb (s+d) (Or.inl rfl))
  have h2 := abs_le.mp (hb (s-d) (Or.inr (Or.inl rfl)))
  have h3 := abs_le.mp (hb s (Or.inr (Or.inr rfl)))
  unfold gap
  rw [abs_le]
  constructor <;> linarith

def Approximable (m : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (b : ℝ) :=
  ∃ C : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (d : ℝ), m n * (b + 4*d^2) < δ →
      |f n d - d^2*C n| ≤ 4 * ε * (m n * (b + 4*d^2))

theorem Rare.approximable (he : Rare μ S E L) (hx : Integrable (fun x => x^2) μ)
    (hs : Finite μ S) (hh : HasExpansion μ K hs) (s : ℝ) :
    Approximable (fun n => μ.real (E n)) (fun n => gap (profile μ S (E n)) s) (size s L) := by
  obtain ⟨D,B,hb⟩ := hh
  let C := fun n => B (step μ (he.meas n)) (step μ (he.meas n)) - 2*K*μ.real (E n)
  refine ⟨C,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,ha⟩ := hb ε hε
  refine ⟨δ,hδ,?_⟩
  intro n d hd
  let I := E n
  have hi : MeasurableSet I := he.meas n
  have ht := gap_estimate (P := fun v => reduced μ K (put S I v)) (c := reduced μ K S)
    (Q := fun v => model D B (inc hs (put_finite hs hi v)))
    (s := s) (d := d) (r := ε * (μ.real I * (size s L + 4*d^2))) (by
      intro v hv
      have hl := radius hs hi (he.bound n) s d v hv
      exact (ha _ _ (hl.trans_lt hd)).trans (mul_le_mul_of_nonneg_left hl hε.le))
  rw [reduced_spread hx hs hi K,model_gap D B hs hi] at ht
  change |gap (profile μ S I) s d - d^2 *
    (B (step μ hi) (step μ hi) - 2*K*μ.real I)| ≤ 4*ε*(μ.real I * (size s L + 4*d^2))
  convert ht using 1
  · congr 1
    ring
  · ring

end Spike

end Wits.Gaussian.V11

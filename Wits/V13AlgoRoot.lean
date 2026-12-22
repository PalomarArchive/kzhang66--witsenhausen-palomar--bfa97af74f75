/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotConvergence

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

def covers3 (ε : ℚ) (j : ℕ) : Prop :=
  ((j:ℚ)*ε)^2 ≤ 3 ∧ 3 ≤ ((j:ℚ)*ε + ε)^2

instance (ε : ℚ) (j : ℕ) : Decidable (covers3 ε j) := by unfold covers3;infer_instance

theorem covers_exists (h : 0 < ε) : ∃ n, covers3 ε n := by
  have hp : (0:ℝ) < ε := by exact_mod_cast h
  let y := Real.sqrt 3 / (ε:ℝ)
  let n := ⌊y⌋₊
  have hl : (n:ℝ) * (ε:ℝ) ≤ Real.sqrt 3 := (le_div_iff₀ hp).mp
    (Nat.floor_le (show 0 ≤ y by unfold y;positivity))
  have hu : Real.sqrt 3 < (n:ℝ) * (ε:ℝ) + (ε:ℝ) := by
    simpa only [add_mul,one_mul] using (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one y)
  have h₁ := pow_le_pow_left₀ (by positivity) hl 2
  have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu.le 2
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at h₁ h₂
  exact ⟨n,by unfold covers3; exact_mod_cast And.intro h₁ h₂⟩

def rt : Raw := fun ε =>
  if h : 0 < ε then (Nat.find (covers_exists h) : ℚ)*ε else 0

theorem rt_ok : Valid rt (Real.sqrt 3) := by
  constructor
  intro ε h
  rw [rt,dif_pos h]
  let j := Nat.find (covers_exists h)
  obtain ⟨h₁,h₂⟩ := Nat.find_spec (covers_exists h)
  have hl : ((j:ℝ)*(ε:ℝ))^2 ≤ 3 := by exact_mod_cast h₁
  have hu : (3:ℝ) ≤ ((j:ℝ)*(ε:ℝ) + ε)^2 := by exact_mod_cast h₂
  have h' : (0:ℝ) < ε := by exact_mod_cast h
  have hs := (Real.sqrt_le_iff).mpr ⟨by positivity,hu⟩
  have ht := (Real.le_sqrt (by positivity) (by norm_num)).mpr hl
  push_cast
  change |(j:ℝ)*ε - Real.sqrt 3| ≤ (ε:ℝ)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Wits.Gaussian.V13.Knots.Algo

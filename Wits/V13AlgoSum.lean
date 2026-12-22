/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoCandidates

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

def rawSum {ι : Type} (J : Finset ι) (r : ι → Raw) : Raw :=
  fun ε => ∑ i ∈ J, r i (ε/((J.card:ℚ)+1))

theorem sum_valid {ι : Type} {J : Finset ι} {r : ι → Raw} {v : ι → ℝ}
    (h : ∀ i ∈ J, Valid (r i) (v i)) : Valid (rawSum J r) (∑ i ∈ J, v i) := by
  constructor
  intro ε he
  have hp : (0:ℝ) < ε := by exact_mod_cast he
  have hh : (0:ℚ) < ε/((J.card:ℚ)+1) := by positivity
  rw [rawSum,Rat.cast_sum,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (Finset.sum_le_card_nsmul _ _ ((ε:ℝ)/(J.card+1)) (fun i hi => by
    simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one] using (h i hi).ok hh))
  rw [nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

open Quad Grid Cutoff

def readTable (a : Plant) (m n : ℕ) (v : ℤ → ℚ) (r : ℚ → Raw) :=
  plus (r 0) (rawSum (labels m n) (fun i =>
    prod (unitMass a (wall 8 0 n i) (wall 8 0 n (i+1))) (plus (r (v i)) (neg (r 0)))))

theorem readTable_valid (h : Matches a p) (m n : ℕ) (v : ℤ → ℚ)
    {f : ℝ → ℝ} {r : ℚ → Raw} (hf : ∀ x : ℚ, Valid (r x) (f x)) :
    Valid (readTable a m n v r) (∫ x, f (stateRead m n v x) ∂p.source) := by
  have ht := integral_table p.source (by norm_num : (0:ℚ) < 8) 0 m n v f
  norm_num only [Rat.cast_ofNat,Rat.cast_zero,add_zero] at ht
  unfold stateRead
  rw [ht]
  have hz : Valid (r 0) (f 0) := by simpa using hf 0
  refine hz.add (sum_valid fun i _ => ?_)
  rw [sub_eq_add_neg]
  exact (actual_mass h (walls (by norm_num : (0:ℚ)<8) 0 n i)).mul ((hf _).add hz.negated)

end Wits.Gaussian.V13.Knots.Algo

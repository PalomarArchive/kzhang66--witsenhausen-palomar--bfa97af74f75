/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndUnbounded
public import Wits.V13InverseSmall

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

open Inverse

theorem can_choose (m : ℕ) : ∃ i : ℕ, m ≤ i^4 :=
  ⟨m, Nat.le_self_pow (by decide) m⟩

def outer (m : ℕ) := Nat.find (can_choose m)

theorem outer_eq (m : ℕ) : outer m = ⌈cutoff m⌉₊ := by
  have ht (j : ℕ) : m ≤ j^4 ↔ ⌈cutoff m⌉₊ ≤ j := by
    rw [Nat.ceil_le]
    have h : 0 ≤ cutoff m := by unfold cutoff; positivity
    rw [←pow_le_pow_iff_left₀ h (by positivity) (by decide : (4:ℕ) ≠ 0),cutoff_pow]
    exact_mod_cast Iff.rfl
  exact le_antisymm (Nat.find_min' (can_choose m) ((ht _).mpr le_rfl))
    ((ht _).mp (Nat.find_spec (can_choose m)))

def exterior (m : ℕ) := {x : ℝ | (outer m:ℝ) < |x|}

noncomputable def tailBill (p : Parameters) (A : ℝ → ℝ) (m : ℕ) :=
  ∫ x in exterior m, Knots.bill p A x 0 ∂p.source

theorem zero_pos (p : Parameters) (A : ℝ → ℝ) (x : ℝ) :
    0 ≤ Knots.bill p A x 0 :=
  add_nonneg (mul_nonneg p.Kpos.le (sq_nonneg _)) (R_nn _ _)

theorem zero_int (p : Parameters) (A : ℝ → ℝ) :
    Integrable (fun x => Knots.bill p A x 0) p.source := by
  simp only [Knots.bill,row,zero_sub,neg_sq]
  exact (p.source_moment.1.const_mul _).add (integrable_const _)

theorem zero_limit (p : Parameters) (hM : 0 ≤ M) {U : ℕ → ℝ → ℝ}
    (h : ∀ m y, |p.fit (U m) y| ≤ 2*|y|+M) :
    Tendsto (fun m : ℕ => (m:ℝ)^4 * tailBill p (U m) m) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (vanishes p M)
  · intro m
    exact mul_nonneg (by positivity) (integral_nonneg (zero_pos p (U m)))
  intro m
  have he : exterior m ⊆ tailset m := by
    intro x hx
    exact lt_of_le_of_lt (Nat.le_ceil _) (show (⌈cutoff m⌉₊:ℝ) < |x| by rw [←outer_eq];exact hx)
  have hj := setIntegral_mono_set (s := exterior m) (t := tailset m)
    (zero_int p (U m)).integrableOn (.of_forall (zero_pos p (U m))) (Eventually.of_forall he)
  apply (mul_le_mul_of_nonneg_left hj (show (0:ℝ) ≤ (m:ℝ)^4 by positivity)).trans
  rw [←integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (by positivity)
    (zero_pos p (U m) x)) (tail_moment p M).integrableOn ?_
  filter_upwards [ae_restrict_mem (tailset_meas m)] with x hx
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (point p M m hx)
  have hv := Knots.cap_pos p hM
  simp only [Knots.bill,row,Pzero,zero_sub,neg_sq]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ p.Kpos.le) ((Inverse.risk hM (h m) 0).trans ?_)
  · rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg x]) _
  simp only [abs_zero,mul_zero,zero_add]
  exact pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg x]) _

theorem stage_tails (h : Matches a p) (Q : ℕ → ℕ) :
    Tendsto (fun m : ℕ => (m:ℝ)^4 * tailBill p ((output h).U (Q m)) m) atTop (𝓝 0) :=
  zero_limit (U := fun m => (output h).U (Q m)) p
    (by exact_mod_cast (stageLimit_pos a).le) (fun m => fit_size h (Q m))

end Wits.Gaussian.V13.Design.Mesh

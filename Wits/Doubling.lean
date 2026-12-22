/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FiveTests
public import Wits.PrefixMachine

@[expose] public section
/- The stopping rule on rational upper bounds, and the strictly
   increasing padded square used in the actual selection rule. -/
open Set Filter Topology
namespace Wits.Gaussian.Parameters
open Search
set_option maxHeartbeats 900000
def candidate (u i : ℕ) := u*2^i
def passTest (z : ℕ → ℕ → ℚ) (u q i : ℕ) : Prop :=
  q+1 ≤ (candidate u i)^2 ∧ z q (candidate u i) < Machine.delta q / 100
instance (z : ℕ → ℕ → ℚ) (u q i : ℕ) : Decidable (passTest z u q i) := by
  unfold passTest;infer_instance
def firstTest (z : ℕ → ℕ → ℚ) (u q : ℕ) (h : ∃ i, passTest z u q i) := Nat.find h
def padSizes (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => max (N 0) 1
  | q+1 => max (N (q+1)) (padSizes N q+1)

theorem padded (N : ℕ → ℕ) :
    StrictMono (padSizes N) ∧ ∀ q, N q ≤ padSizes N q := by
  refine ⟨strictMono_nat_of_lt_succ (fun q => ?_),?_⟩
  · rw [padSizes]
    exact Nat.lt_succ_of_le (le_refl _) |>.trans_le (le_max_right _ _)
  intro q
  cases q <;> rw [padSizes] <;> exact le_max_left _ _

theorem pad_linear {A : ℕ} (ha : 0 < A) {N : ℕ → ℕ} (hn : ∀ q, N q ≤ A*(q+1)) (q : ℕ) :
    padSizes N q ≤ A*(q+1) := by
  induction q with
  | zero => rw [padSizes];exact max_le (hn _) (by simp; omega)
  | succ i ih =>
    rw [padSizes]
    exact max_le (hn _) (by rw [Nat.mul_succ A (i+1)];omega)

theorem pass_equiv (z : ℕ → ℕ → ℚ) (u q i : ℕ) : passTest z u q i ↔
    q+1 ≤ (candidate u i)^2 ∧ (z q (candidate u i):ℝ) < tau q := by
  unfold passTest
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  rw [Machine.delta_eq]
  rfl

theorem candidate_ge (u i : ℕ) : u ≤ candidate u i :=
  Nat.le_mul_of_pos_right u (by positivity)

theorem stop_linear {L u : ℕ} {z : ℕ → ℕ → ℚ} (hu : 0 < u)
    (ht : ∀ q m : ℕ, L*(q+1) ≤ m^2 → q+1 ≤ m^2 ∧ (z q m:ℝ) < tau q) (q : ℕ) :
    ∃ i, passTest z u q i ∧ (∀ j < i, ¬ passTest z u q j) ∧
      (candidate u i)^2 ≤ (u^2+4*L)*(q+1) := by
  have h0 (i) (h : L*(q+1) ≤ (candidate u i)^2) : passTest z u q i :=
    (pass_equiv _ _ _ _).mpr (ht _ _ h)
  have h : ∃ i, passTest z u q i := by
    let i := L*(q+1)
    have hw : i < candidate u i := (Nat.lt_two_pow_self : i < 2^i).trans_le (Nat.le_mul_of_pos_left _ hu)
    exact ⟨i,h0 i (by change i ≤ _;nlinarith)⟩
  refine ⟨firstTest z u q h,Nat.find_spec h,fun _ hj => Nat.find_min h hj,?_⟩
  generalize hh : firstTest z u q h = k
  cases k with
  | zero =>
    simp only [candidate,pow_zero,mul_one]
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))
  | succ j =>
    have h1 : j < Nat.find h := by change j < firstTest z u q h;omega
    have hb := not_le.mp (mt (h0 j) (Nat.find_min h h1))
    rw [show candidate u (j+1) = candidate u j * 2 by rw [candidate,candidate,pow_succ,mul_assoc]]
    nlinarith [Nat.zero_le (u^2*(q+1))]

structure Plan (p : Parameters) where
  u : ℕ
  z : ℕ → ℕ → ℚ
  start : p.startOK u
  bounds : ∀ q m, p.cutoffTest m ≤ (z q m:ℝ)
  stop : ℕ → ℕ
  passed : ∀ q, passTest z u q (stop q)
  first : ∀ q j, j < stop q → ¬passTest z u q j
  A : ℕ
  pos : 0 < A
  linear : ∀ q, (candidate u (stop q))^2 ≤ A*(q+1)

theorem plan_from_upper (p : Parameters) {z : ℕ → ℕ → ℚ} {u : ℕ}
    (hu : p.startOK u) (hz : p.testEncloses z) :
    ∃ w : p.Plan, w.u = u ∧ w.z = z := by
  obtain ⟨L,hL,h⟩ := p.all_large_pass hz
  choose i hi hfirst hlin using stop_linear (p.start_positive hu) h
  exact ⟨⟨u,z,hu,(fun q m => (hz q m).1),i,hi,hfirst,u^2+4*L,by positivity,hlin⟩,rfl,rfl⟩

theorem plan_exists (p : Parameters) : Nonempty p.Plan := by
  obtain ⟨u,hu⟩ := p.start_exists
  obtain ⟨z,hz⟩ := p.rounded_test
  obtain ⟨w,_⟩ := p.plan_from_upper hu hz
  exact ⟨w⟩

namespace Plan
variable {p : Parameters} (w : p.Plan)
def m (q : ℕ) := candidate w.u (w.stop q)
def N := padSizes (fun q => gridN (w.m q))
def width (q : ℕ) := 2*(w.N q)^2

theorem cutoff_checks (q : ℕ) : p.Checks q (w.m q) := by
  have h := (pass_equiv _ _ _ _).mp (w.passed q)
  exact p.checks_of_test (p.start_later w.start (candidate_ge _ _)) h.1
    ((w.bounds q _).trans h.2.le)

theorem dimensions (q : ℕ) : gridN (w.m q) ≤ w.N q ∧ w.N q ≤ 100*w.A*(q+1) := by
  refine ⟨(padded (fun i => gridN (w.m i))).2 q,pad_linear (N := fun i => gridN (w.m i)) (by have := w.pos;positivity) ?_ q⟩
  intro j
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (w.linear _)

theorem growing : StrictMono w.N := (padded _).1
theorem width_growing : StrictMono w.width := by
  intro i j hij
  have h := w.growing hij
  unfold width
  nlinarith

theorem descriptions (q : ℕ) :
    (∑ j ∈ Finset.range (q+1), 2^(w.width j)) ≤
      (2:ℕ)^((1+2*(100*w.A)^2)*(q+1)^2) := by
  have h (j : ℕ) (hj : j ∈ Finset.range (q+1)) :
      2^(w.width j) ≤ (2:ℕ)^(2*(100*w.A*(q+1))^2) := by
    have h1 := (w.dimensions j).2.trans
      (Nat.mul_le_mul_left _ (show j+1 ≤ q+1 from Finset.mem_range.mp hj))
    unfold width
    gcongr
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self : q+1 < 2^(q+1)).le)
  rw [← pow_add]
  gcongr <;> try norm_num
  nlinarith
end Plan
end Wits.Gaussian.Parameters

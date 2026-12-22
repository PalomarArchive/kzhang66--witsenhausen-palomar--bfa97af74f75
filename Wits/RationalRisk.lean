/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CellFormula

@[expose] public section
/- Executable finite sums with a common precision allocated using
   the absolute coefficients. All arithmetic in the programs is rational. -/
open MeasureTheory
namespace Wits.Gaussian.Quad
open Cutoff
set_option maxHeartbeats 1300000

def precisionFor (I : Finset ℤ) (c : ℤ → ℚ) (ε : ℚ) : ℕ :=
  Nat.log2 ⌈(∑ i ∈ I, |c i|)/ε⌉₊ + 1

theorem precisionFor_ok (I : Finset ℤ) (c : ℤ → ℚ) {ε : ℚ} (he : 0 < ε) :
    (∑ i ∈ I, |(c i:ℝ)|)*(1/2:ℝ)^(precisionFor I c ε) ≤ ε := by
  let u := (∑ i ∈ I, |c i|)/ε
  have h : u ≤ ((2:ℕ)^(precisionFor I c ε):ℚ) := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (Nat.lt_log2_self (n := ⌈u⌉₊)).le
  have h' := (div_le_iff₀ he).mp h
  rw [one_div_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm (ε:ℝ)]
  exact_mod_cast h'

theorem sum_error (I : Finset ℤ) (c f : ℤ → ℚ) (g : ℤ → ℝ) {ε : ℚ} (he : 0 < ε)
    (hh : ∀ i ∈ I, |(f i:ℝ)-g i| ≤ (1/2:ℝ)^(precisionFor I c ε)) :
    |((∑ i ∈ I, f i * c i : ℚ):ℝ) - ∑ i ∈ I, g i*(c i:ℝ)| ≤ ε := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (precisionFor_ok I c he)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hh i hi) (abs_nonneg _)

def signalMean (s : ℚ) (m n : ℕ) (v : ℤ → ℚ) (ε : ℚ) :=
  let j := precisionFor (labels m n) v ε
  ∑ i ∈ labels m n, scaledMass s (wall 8 0 n i) (wall 8 0 n (i+1)) j * v i

def difference (u : ℚ) (v : ℤ → ℚ) (i : ℤ) := (u-v i)^2-u^2
def price (m n : ℕ) (v : ℤ → ℚ) (u ε : ℚ) :=
  let c := difference u v
  let j := precisionFor (labels m n) c ε
  u^2 + ∑ i ∈ labels m n, mass (wall 1 u n i) (wall 1 u n (i+1)) j * c i

def rowPrice (k : ℚ) (m n : ℕ) (v : ℤ → ℚ) (x u ε : ℚ) :=
  k^2*(u-x)^2 + price m n v u ε

theorem signalMean_ok (p : Parameters) {s ε : ℚ} (hs : (s:ℝ) = p.σ) (he : 0 < ε)
    (m n : ℕ) (v : ℤ → ℚ) :
    |(signalMean s m n v ε:ℝ) - ∫ x, stateRead m n v x ∂p.source| ≤ ε := by
  rw [signal_integral]
  exact sum_error _ v _ _ he (fun i _ => scaled_correct p (walls (by norm_num : (0:ℚ)<8) 0 n i) hs _)

theorem price_ok (m n : ℕ) (v : ℤ → ℚ) (u : ℚ) {ε : ℚ} (he : 0 < ε) :
    |(price m n v u ε:ℝ) - R (table m n v) u| ≤ ε := by
  let c := difference u v
  let j := precisionFor (labels m n) c ε
  have h := sum_error (labels m n) c (fun i => mass (wall 1 u n i) (wall 1 u n (i+1)) j)
    (fun i => noise.real (slot 1 u n i)) he (fun i _ => mass_correct (walls zero_lt_one u n i) j)
  rw [risk_integral]
  simpa only [price,c,j,difference,Rat.cast_add,Rat.cast_pow,Rat.cast_sub,add_sub_add_left_eq_sub]
    using h

theorem rowPrice_ok {k ε : ℚ} (he : 0 < ε) (m n : ℕ) (v : ℤ → ℚ) (x u : ℚ) :
    |(rowPrice k m n v x u ε:ℝ) - row ((k:ℝ)^2) (R (table m n v)) x u| ≤ ε := by
  rw [rowPrice,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_pow,Rat.cast_sub,
    row,add_sub_add_left_eq_sub]
  exact price_ok m n v u he
end Wits.Gaussian.Quad

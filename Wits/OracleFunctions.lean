/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OracleArithmetic

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Oracle
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

namespace Name
variable {x y : ℝ}
def relabel (a : Name x) (h : x = y) : Name y := ⟨a.read,fun he => by rw [←h];exact a.ok he⟩

def zero : Name 0 := (fixed 0).relabel Rat.cast_zero
def one : Name 1 := (fixed 1).relabel Rat.cast_one
def two : Name 2 := (fixed 2).relabel (by norm_num)
def four : Name 4 := (fixed 4).relabel (by norm_num)

def raise (a : Name x) : (n : ℕ) → Name (x^n)
  | 0 => one.relabel (pow_zero _).symm
  | n+1 => ((a.raise n).times a).relabel (pow_succ _ _).symm

def smallExp (a : Name x) (hx : 0 ≤ x) : Name (Real.exp (-x)) where
  read ε := expQ (max 0 (a.read (ε/2))) (ε/2)
  ok := by
    intro ε he
    let u := max 0 (a.read (ε/2))
    have hu : 0 ≤ u := le_max_left _ _
    have hp : (0:ℝ) ≤ u := by exact_mod_cast hu
    obtain ⟨hl,hr⟩ := expQ_error hu (half_pos he)
    have hm : |(u:ℝ)-x| ≤ (↑(ε/2:ℚ):ℝ) := by
      rw [show (u:ℝ) = max 0 (a.read (ε/2):ℝ) by simp [u]]
      conv_lhs => arg 1;rhs;rw [←max_eq_right hx]
      apply (abs_max_sub_max_le_max _ _ _ _).trans
      exact max_le (by rw [sub_self,abs_zero];positivity) (a.ok (half_pos he))
    have hd : |Real.exp (-(u:ℝ))-Real.exp (-x)| ≤ (↑(ε/2:ℚ):ℝ) := by
      rcases le_total (u:ℝ) x with hb|hb
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hb)))]
        linarith only [exp_diff (neg_nonpos.mpr hp) (neg_le_neg hb),(abs_le.mp hm).1]
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg hb)))]
      linarith only [exp_diff (neg_nonpos.mpr hx) (neg_le_neg hb),(abs_le.mp hm).2]
    apply (abs_sub_le _ (Real.exp (-(u:ℝ))) _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    apply (add_le_add hr hd).trans
    push_cast;linarith

def rangeSum {f : ℕ → ℝ} : (n : ℕ) → (∀ i, i < n → Name (f i)) →
    Name (∑ i ∈ Finset.range n, f i)
  | 0,_ => zero.relabel (by simp)
  | n+1,h => ((rangeSum n (fun i hi => h i (by omega))).plus (h n (by omega))).relabel
      (Finset.sum_range_succ f n).symm

end Name
end Wits.Gaussian.Oracle

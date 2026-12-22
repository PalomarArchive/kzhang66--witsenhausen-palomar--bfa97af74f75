/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Search

@[expose] public section
/- Binary rows of Sec. 3.1 expressed using their integer prefix ranks.
   The truncation error includes the two possible endpoint expansions. -/
open Filter Topology Set
noncomputable section
namespace Wits.Search
def fraction (r : Bits) (n : ℕ) : ℝ := (rank r n:ℝ) * (1/2:ℝ)^n
def coeff (r : Bits) (n : ℕ) : ℝ := 1-2*fraction r n
def remainder (x : ℝ) : ℕ → ℝ
| 0 => x
| i+1 => if remainder x i < 1/2 then 2*remainder x i else 2*remainder x i-1
def encode (x : ℝ) : Bits := fun n => decide (1/2 ≤ remainder x n)

theorem fraction_step (r : Bits) (i : ℕ) : fraction r (i+1) =
    fraction r i + (r i).toNat*(1/2:ℝ)^(i+1) := by
  unfold fraction
  rw [rank,pow_succ]
  push_cast
  ring

theorem in_unit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) : remainder x n ∈ Icc (0:ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [remainder]
    split <;> constructor <;> linarith [ih.1,ih.2]

theorem exact_digits (x : ℝ) (n : ℕ) :
    fraction (encode x) n + (1/2:ℝ)^n * remainder x n = x := by
  induction n with
  | zero => simp [fraction,rank,remainder]
  | succ n ih =>
    rw [fraction_step,remainder,pow_succ]
    by_cases h : remainder x n < 1/2
    · rw [if_pos h,show encode x n = false by exact decide_eq_false (not_le.mpr h)]
      simp only [Bool.toNat_false,Nat.cast_zero]
      linarith
    · rw [if_neg h,show encode x n = true by exact decide_eq_true (le_of_not_gt h)]
      simp only [Bool.toNat_true,Nat.cast_one]
      linarith

theorem row_approx (a : ℝ) (ha : |a| ≤ 1) :
    ∃ r : Bits, (∀ n, |coeff r n-a| ≤ 2*(1/2:ℝ)^n) ∧
      Tendsto (coeff r) atTop (𝓝 a) := by
  let x := (1-a)/2
  have hx : x ∈ Icc (0:ℝ) 1 := by unfold x; constructor <;> linarith [abs_le.mp ha]
  have h (n : ℕ) : |coeff (encode x) n-a| ≤ 2*(1/2:ℝ)^n := by
    have h1 := in_unit hx n
    have hn : 0 < (1/2:ℝ)^n := by positivity
    have e : coeff (encode x) n - a = 2*((1/2:ℝ)^n*remainder x n) := by
      unfold coeff
      linarith [exact_digits x n,show 2*x = 1-a by unfold x; ring]
    rw [e,abs_of_nonneg (by exact mul_nonneg (by norm_num) (mul_nonneg hn.le h1.1))]
    linarith [mul_le_mul_of_nonneg_left h1.2 hn.le]
  refine ⟨encode x,h,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually_lt_const (show 0 < ε/2 by linarith)] with n hn
  rw [Real.dist_eq]
  linarith [h n]

theorem pref_mono (r : Bits) : Monotone (fraction r) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [fraction_step]
  exact le_add_of_nonneg_right (by positivity)

theorem pref_upper (r : Bits) : Antitone (fun n => fraction r n+(1/2:ℝ)^n) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [fraction_step,pow_succ]
  have hh : (0:ℝ) < (1/2:ℝ)^i := by positivity
  cases h : r i <;> norm_num
  linarith

theorem agreement {r s : Bits} {n : ℕ} (h : rank r n = rank s n)
    {a b : ℝ} (ha : Tendsto (coeff r) atTop (𝓝 a)) (hb : Tendsto (coeff s) atTop (𝓝 b)) :
    |a-b| ≤ 2*(1/2:ℝ)^n := by
  have e : fraction r n = fraction s n := by unfold fraction; rw [h]
  have h₁ (t : Bits) (m : ℕ) (hm : n ≤ m) : fraction t m ≤ fraction t n+(1/2:ℝ)^n := by
    have he : fraction t m+(1/2:ℝ)^m ≤ fraction t n+(1/2:ℝ)^n := pref_upper t hm
    linarith [show 0 < (1/2:ℝ)^m by positivity]
  apply le_of_tendsto (ha.sub hb).abs
  filter_upwards [eventually_ge_atTop n] with m hm
  change |coeff r m-coeff s m| ≤ _
  unfold coeff
  rw [abs_le]
  constructor <;> linarith [h₁ r m hm,h₁ s m hm,pref_mono r hm,pref_mono s hm]

theorem row_order {r s : Bits} (h : Before r s) {a b : ℝ}
    (ha : Tendsto (coeff r) atTop (𝓝 a)) (hb : Tendsto (coeff s) atTop (𝓝 b)) : b ≤ a := by
  apply le_of_tendsto_of_tendsto hb ha
  apply Filter.Eventually.of_forall
  intro i
  have e : (rank r i : ℝ) ≤ rank s i := by exact_mod_cast h i
  change coeff s i ≤ coeff r i
  unfold coeff fraction
  linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ (1/2:ℝ)^i by positivity)]
end Wits.Search

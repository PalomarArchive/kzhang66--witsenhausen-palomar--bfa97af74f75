/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OracleName

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Oracle
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

namespace Name
variable {x y : ℝ}

def times (a : Name x) (b : Name y) : Name (x*y) where
  read ε :=
    let δ := min 1 (ε/(a.cap+b.cap+1))
    a.read δ*b.read δ
  ok := by
    intro ε he
    let δ := min 1 (ε/(a.cap+b.cap+1))
    have hu := a.cap_pos
    have hv := b.cap_pos
    have hd : 0 < δ := lt_min zero_lt_one (div_pos he (by positivity))
    have hd' : (δ:ℝ) ≤ 1 := by exact_mod_cast (min_le_left (1:ℚ) (ε/(a.cap+b.cap+1)))
    have ht : (δ:ℝ)*((a.cap:ℝ)+b.cap+1) ≤ ε := by
      exact_mod_cast (le_div_iff₀ (by positivity : 0 < a.cap+b.cap+1)).mp
        (min_le_right (1:ℚ) (ε/(a.cap+b.cap+1)))
    have h1 : |(a.read δ:ℝ)| ≤ (a.cap:ℝ)+1 := by
      linarith only [a.ok hd,a.capped,hd',abs_sub_abs_le_abs_sub (a.read δ:ℝ) x]
    change |((a.read δ*b.read δ:ℚ):ℝ)-x*y| ≤ ε
    rw [Rat.cast_mul,show (a.read δ:ℝ)*(b.read δ:ℝ)-x*y =
      a.read δ*((b.read δ:ℝ)-y)+((a.read δ:ℝ)-x)*y by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul h1 (b.ok hd) (abs_nonneg _) ((abs_nonneg _).trans h1))
      (mul_le_mul (a.ok hd) b.capped (abs_nonneg _) (by positivity))).trans
    linarith only [ht]

def sq (a : Name x) : Name (x^2) := by
  rw [pow_two];exact a.times a

def lowerAt (a : Name x) (n : ℕ) :=
  a.read ((1/2:ℚ)^n) - (1/2:ℚ)^n

theorem lowerAt_le (a : Name x) (n : ℕ) : (a.lowerAt n:ℝ) ≤ x := by
  have h := (abs_le.mp (a.ok (by positivity : 0 < (1/2:ℚ)^n))).2
  rw [lowerAt,Rat.cast_sub]
  linarith

theorem exists_pos (a : Name x) (hx : 0 < x) : ∃ n, 0 < a.lowerAt n := by
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).eventually_lt_const (half_pos hx)).exists
  have h := (abs_le.mp (a.ok (by positivity : 0 < (1/2:ℚ)^n))).1
  refine ⟨n,Rat.cast_pos (K := ℝ) |>.mp ?_⟩
  unfold lowerAt
  push_cast at h ⊢
  linarith

def floor (a : Name x) (hx : 0 < x) := a.lowerAt (Nat.find (a.exists_pos hx))
theorem floor_pos (a : Name x) (hx : 0 < x) : 0 < a.floor hx := Nat.find_spec (a.exists_pos hx)
theorem floor_le (a : Name x) (hx : 0 < x) : (a.floor hx:ℝ) ≤ x := a.lowerAt_le _

def invert (a : Name x) (hx : 0 < x) : Name x⁻¹ where
  read ε := (max (a.floor hx) (a.read (ε*(a.floor hx)^2)))⁻¹
  ok := by
    intro ε he
    have hl := a.floor_le hx
    have hp : (0:ℝ) < a.floor hx := by exact_mod_cast a.floor_pos hx
    let r := ε*(a.floor hx)^2
    have hr : 0 < r := by have := a.floor_pos hx;unfold r;positivity
    have hh : |max (a.floor hx:ℝ) (a.read r:ℝ)-x| ≤ r := by
      have hb := abs_le.mp (a.ok hr)
      rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
      exact ⟨le_max_of_le_right (by linarith [hb.1]),max_le (by linarith [hb.2,hb.1]) (by linarith [hb.2])⟩
    rw [Rat.cast_inv,Rat.cast_max]
    let z := max (a.floor hx:ℝ) (a.read r:ℝ)
    have hz : (a.floor hx:ℝ) ≤ z := le_max_left _ _
    have hz' := hp.trans_le hz
    change |z⁻¹-x⁻¹| ≤ ε
    rw [←one_div,←one_div,div_sub_div _ _ hz'.ne' hx.ne',one_mul,mul_one,abs_div,
      abs_of_pos (mul_pos hz' hx),abs_sub_comm,div_le_iff₀ (mul_pos hz' hx)]
    apply hh.trans
    unfold r
    rw [Rat.cast_mul,Rat.cast_pow,pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hz hl hp.le hz'.le) (by exact_mod_cast he.le)

def over (a : Name x) (b : Name y) (hy : 0 < y) : Name (x/y) := by
  let r := fun ε : ℚ => (max (b.floor hy) (b.read (ε*(b.floor hy)^2)))⁻¹
  refine ⟨fun ε => let δ := min 1 (ε/(a.cap+(|r 1|+1)+1)); a.read δ*r δ, ?_⟩
  intro ε he
  rw [div_eq_mul_inv x y]
  exact (a.times (b.invert hy)).ok he

end Name

end Wits.Gaussian.Oracle

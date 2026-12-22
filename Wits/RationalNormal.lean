/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CellMass

@[expose] public section
/- A terminating rational program for interval masses. The conservative
   mesh count prioritises an elementary error proof over speed. -/
open Set MeasureTheory ProbabilityTheory
namespace Wits.Gaussian.Quad
set_option maxHeartbeats 1500000

def count (a b m : ℚ) := ⌈factor a b*m^2⌉₊ + 1
def raw (a b m : ℚ) := area a b (count a b m)
def cutoff (j : ℕ) : ℚ := 2^(j+2)
def mass (a b : ℚ) (j : ℕ) : ℚ :=
  let m := cutoff j
  raw a b m / raw (-m) m m
def scaledMass (s a b : ℚ) (j : ℕ) := mass (a/s) (b/s) j

theorem raw_error {a b m : ℚ} (hab : a ≤ b) (hm : 0 < m) :
    |unitFactor*(raw a b m:ℝ)-noise.real (Ico (a:ℝ) (b:ℝ))| ≤ 1/(m:ℝ)^2 := by
  have h : 0 < count a b m := Nat.succ_pos _
  apply (mass_error h hab).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show factor a b*m^2 ≤ (count a b m:ℚ) by
    apply (Nat.le_ceil _).trans
    exact Nat.cast_le.mpr (Nat.le_succ _))

theorem denominator {m : ℚ} (hm : 0 < m) :
    |unitFactor*(raw (-m) m m:ℝ)-1| ≤ 2*(1/(m:ℝ)^2) := by
  have h := raw_error (neg_le_self hm.le) hm
  rw [Rat.cast_neg] at h
  have ht := normalization_error (show 0 < (m:ℝ) by exact_mod_cast hm)
  have hl : noise.real (Ico (-(m:ℝ)) m) ≤ 1 := measureReal_le_one
  have hh := (abs_nonneg _).trans h
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

theorem divide {A B p ε : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hε : ε ≤ 1/4)
    (ha : |A-p| ≤ ε) (hb : |B-1| ≤ 2*ε) : |A/B-p| ≤ 6*ε := by
  have h0 := (abs_nonneg _).trans ha
  have hB : 1/2 ≤ B := by linarith [(abs_le.mp hb).1]
  have hpos : 0 < B := by linarith
  have h1 : |A-p*B| ≤ 3*ε := by
    apply (abs_sub_le _ p _).trans
    rw [show p-p*B = p*(1-B) by ring,abs_mul,abs_of_nonneg hp,abs_sub_comm 1]
    linarith [mul_le_of_le_one_left (abs_nonneg (B-1)) hp']
  rw [div_sub' hpos.ne',abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  rw [mul_comm B p]
  nlinarith

theorem cutoff_large (j : ℕ) : 4 ≤ (cutoff j:ℝ) := by
  simp only [cutoff,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_mul,pow_add]
  linarith [show (1:ℝ) ≤ 2^j from one_le_pow₀ (by norm_num)]

theorem cutoff_precision (j : ℕ) : 6*(1/(cutoff j:ℝ)^2) ≤ (1/2:ℝ)^j := by
  simp only [cutoff,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_mul,pow_add,one_div_pow]
  have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem mass_correct {a b : ℚ} (hab : a ≤ b) (j : ℕ) :
    |(mass a b j:ℝ)-noise.real (Ico (a:ℝ) (b:ℝ))| ≤ (1/2:ℝ)^j := by
  have hm : 0 < cutoff j := by unfold cutoff;positivity
  have he : 1/(cutoff j:ℝ)^2 ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [cutoff_large j]
  have hh := divide measureReal_nonneg measureReal_le_one he (raw_error hab hm) (denominator hm)
  rw [mul_div_mul_left _ _ norm_pos.ne'] at hh
  unfold mass
  rw [Rat.cast_div]
  exact hh.trans (cutoff_precision j)

theorem scaled_correct (p : Parameters) {a b s : ℚ} (hab : a ≤ b) (hs : (s:ℝ) = p.σ) (j : ℕ) :
    |(scaledMass s a b j:ℝ)-p.source.real (Ico (a:ℝ) (b:ℝ))| ≤ (1/2:ℝ)^j := by
  have hh : 0 < s := by exact_mod_cast (show 0 < (s:ℝ) by rw [hs];exact p.hs)
  rw [scale_cell p (show (a:ℝ) ≤ b by exact_mod_cast hab)]
  simpa only [scaledMass,Rat.cast_div,hs] using
    mass_correct (div_le_div_of_nonneg_right hab hh.le) j
end Wits.Gaussian.Quad

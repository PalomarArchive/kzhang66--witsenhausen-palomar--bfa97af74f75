/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveConstants

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

def idx (s : Sizes) (q : ℕ) := s.offset+4*q
def rad (s : Sizes) (q : ℕ) := s.span*(Nat.sqrt (idx s q)+1)
def win (s : Sizes) (q : ℕ) := s.growth*(rad s q+1)
def count (s : Sizes) (q : ℕ) := 4096*(win s q)^2

variable {s : Sizes} {p : Parameters}
theorem span_large (h : Good p s) (i : ℕ) :
    (i:ℝ)*(256*p.σ^2) ≤ ((s.span*(Nat.sqrt i+1):ℕ):ℝ)^2 ∧
    (i:ℝ)*256 ≤ ((s.span*(Nat.sqrt i+1):ℕ):ℝ)^2 := by
  have hr : (i:ℝ) ≤ ((Nat.sqrt i:ℝ)+1)^2 := by
    rw [sq];exact_mod_cast (Nat.lt_succ_sqrt i).le
  have hh : 256*p.σ^2 ≤ (s.span:ℝ)^2 := by
    linarith [pow_le_pow_left₀ (by have := p.hs;positivity) h.span 2]
  have hg : 256 ≤ (s.span:ℝ)^2 := by
    linarith [pow_le_pow_left₀ (by norm_num) h.span_min 2]
  push_cast
  rw [mul_pow,mul_comm ((s.span:ℝ)^2)]
  exact ⟨mul_le_mul hr hh (by positivity) (by positivity),
    mul_le_mul hr hg (by norm_num) (by positivity)⟩

theorem win_pos (h : Good p s) (q : ℕ) : 0 < win s q := by
  have hh : (0:ℝ) < s.growth := by linarith [h.growth,reach_min p]
  have hg : 0 < s.growth := by exact_mod_cast hh
  unfold win;positivity

theorem wide_ok (h : Good p s) (q : ℕ) : Wide p (win s q) (rad s q) (idx s q) := by
  obtain ⟨h1,h2⟩ := span_large h (idx s q)
  change (idx s q:ℝ)*256 ≤ (rad s q:ℝ)^2 at h2
  refine ⟨h1,h2,?_,?_⟩
  · simp only [win,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    apply le_trans _ (mul_le_mul_of_nonneg_right h.growth (by positivity))
    have hh : 0 ≤ reach p := by linarith [reach_min p]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) (rad s q)]
  have hm : (1:ℝ) ≤ s.growth := by linarith [h.growth,reach_min p]
  have hu : (rad s q:ℝ) ≤ win s q := by
    simp only [win,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact le_trans (by linarith : (rad s q:ℝ) ≤ rad s q + 1) (le_mul_of_one_le_left (by positivity) hm)
  have hw : (idx s q:ℝ) ≤ (win s q:ℝ)^2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (idx s q),pow_le_pow_left₀ (by positivity) hu 2]
  exact_mod_cast hw

def mult (s : Sizes) :=
  4096*s.growth^2*(s.span+1)^2*2*(s.offset+5)

theorem count_linear (s : Sizes) (q : ℕ) : count s q ≤ mult s * (q+1) := by
  let a := Nat.sqrt (idx s q)
  have hu : (a+1)^2 ≤ 2*(idx s q+1) := by
    have he : a*a ≤ idx s q := Nat.sqrt_le _
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) a]
  have hi : idx s q+1 ≤ (s.offset+5)*(q+1) := by unfold idx;nlinarith
  have hv : (rad s q+1)^2 ≤ (s.span+1)^2*(a+1)^2 := by
    rw [←mul_pow]
    apply Nat.pow_le_pow_left
    change s.span*(a+1)+1 ≤ _
    nlinarith
  have ht := le_trans hv (Nat.mul_le_mul_left _ (hu.trans (Nat.mul_le_mul_left _ hi)))
  unfold count win mult
  rw [mul_pow]
  apply le_trans (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_left (s.growth^2) ht))
  exact le_of_eq (by ring)

end Wits.Gaussian.Observe

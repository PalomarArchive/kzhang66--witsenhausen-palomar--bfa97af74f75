/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SecondIntegral
public import Wits.SecondCheck

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Second
open Parameters
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
open Central Trace

variable {p : Parameters} {T : ℝ → ℝ} {c s : ℝ} {k i : ℕ}

theorem left_right (ht : T ∈ p.canonical) (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002)
    (hc : c ∈ Set.Ioo (-5.4:ℝ) 5.4) (ho : onlyAt T c)
    {j v : ℤ} {m : ℕ} (hj : |100*c-(j:ℝ)| ≤ 1)
    (hv : |100*s-(v:ℝ)| ≤ 1) (hr : s ∈ Set.Ioo (0:ℝ) 3) (hm : (m:ℝ)/100 ≤ 6-2*s) :
    rate (perSide j v m + perSide (-j) v m) ≤ both (bill p T) c s := by
  have hp := side_bound ht hk hk' hs hs' hc ho (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1)
    (j := j) (by simpa only [one_mul] using hj) hv hr hm
  have hn := side_bound ht hk hk' hs hs' hc ho (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1)
    (j := -j) (by rw [Int.cast_neg,show 100*((-1:ℝ)*c) - -(j:ℝ) = -(100*c-j) by ring,abs_neg]
                  exact hj) hv hr hm
  simp only [one_mul,neg_one_mul,←sub_eq_add_neg] at hp hn
  unfold both rate
  rw [Nat.cast_add]
  unfold rate at hp hn
  linarith only [hp,hn]

theorem on_bin (ht : T ∈ p.canonical) (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002)
    (hc : c ∈ Set.Ioo (-5.4:ℝ) 5.4) (ho : onlyAt T c)
    (hj : |100*|c|-(2*(k:ℝ)+1)| ≤ 1)
    (hi : i < 150) (hr : s ∈ Set.Ioo ((i:ℝ)/50) ((i+1:ℝ)/50)) :
    rate (one k i) ≤ both (bill p T) c s := by
  have hi' : (i:ℝ)+1 ≤ 150 := by exact_mod_cast hi
  have hr' : s ∈ Set.Ioo (0:ℝ) 3 :=
    ⟨lt_of_le_of_lt (by positivity) hr.1,by linarith [hr.2]⟩
  have hv : |100*s-((2*(i:ℤ)+1:ℤ):ℝ)| ≤ 1 := by
    push_cast; rw [abs_le];constructor <;> linarith [hr.1,hr.2]
  have hm : ((600-4*(i+1):ℕ):ℝ)/100 ≤ 6-2*s := by
    rw [Nat.cast_sub (by omega : 4*(i+1) ≤ 600)]
    push_cast;linarith [hr.2]
  unfold one
  dsimp only
  rcases le_total 0 c with hp|hn
  · apply left_right ht hk hk' hs hs' hc ho _ hv hr' hm
    rw [abs_of_nonneg hp] at hj
    push_cast;exact hj
  rw [add_comm]
  have hl : |100*c-((-(2*(k:ℤ)+1):ℤ):ℝ)| ≤ 1 := by
    rw [abs_of_nonpos hn] at hj
    push_cast
    rw [show 100*c - -(2*(k:ℝ)+1) = -(100* -c - (2*k+1)) by ring,abs_neg]
    exact hj
  simpa only [neg_neg] using left_right ht hk hk' hs hs' hc ho hl hv hr' hm

end Wits.Gaussian.Second

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CoefficientBounds

@[expose] public section
/- Appendix C. The low coefficients are read from an actual square
   prefix. The same finite sum estimate treats P and P'. -/
open Filter Set Topology
noncomputable section
namespace Wits.Gaussian.Cutoff
open Search
set_option maxHeartbeats 900000
def kept (N : ℕ) (r : Bits) := profile (trunc (2*N^2) r)

theorem zero_padding (r : Bits) (N : ℕ) :
    value (trunc N r) = coeff r N := by
  have h (n : ℕ) (hn : N ≤ n) : fraction (trunc N r) n = fraction r N := by
    induction n,hn using Nat.le_induction with
    | base => rw [fraction,rank_trunc];rfl
    | succ i hi ih => rw [fraction_step,ih];simp [trunc,not_lt.mpr hi]
  apply tendsto_nhds_unique (value_lim _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [coeff,coeff,h n hn]

theorem read_bits {j N : ℕ} (hj : j < N) (v : Bool) (r : Bits) :
    value (strand (trunc (2*N^2) r) v j) = coeff (strand r v j) N := by
  rw [← zero_padding]
  congr 1
  funext i
  simp only [strand,trunc,prefix_square,hj,true_and]

theorem kept_error {j N : ℕ} (hj : j < N) (r : Bits) :
    |(kept N r).val j-(profile r).val j| ≤ 2*(1/2:ℝ)^N :=
  square_error (rank_trunc r (2*N^2)) hj false

theorem term_delta {m N : ℕ} (hm : 0 < m) (σ : ℝ) (r : Bits)
    (z : ℕ → ℝ) (hz : ∀ n : ℕ, 0 < n → |z n| ≤ (n:ℝ)*(m:ℝ)^n)
    {n : ℕ} (hn : n ≤ N) :
    |terms σ (kept N r) n*z n - terms σ (profile r) n*z n| ≤
    2*scale σ*N*(2:ℝ)^(5*m^2)*(1/2:ℝ)^N := by
  have hc := scale_pos σ
  cases n with
  | zero => rw [terms,terms,sub_self,abs_zero];positivity
  | succ j =>
    have h := Nat.succ_pos j
    have hw := weight_pos h
    rw [terms,terms,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (mul_pos hc hw)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (kept_error hn r) (by positivity))
      (hz _ h) (abs_nonneg _) (by positivity)).trans ?_
    have h1 := mul_le_mul (show ((j+1:ℕ):ℝ) ≤ (N:ℝ) by exact_mod_cast hn)
      (majorant hm h).le (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h1
      (show 0 ≤ 2*scale σ*(1/2:ℝ)^N by positivity)]

theorem head_error {m : ℕ} (hm : 0 < m) (N : ℕ) (σ : ℝ) (r : Bits)
    (z : ℕ → ℝ) (hz : ∀ n : ℕ, 0 < n → |z n| ≤ (n:ℝ)*(m:ℝ)^n) :
    |(∑ n ∈ Finset.range (N+1), terms σ (kept N r) n*z n) -
      (∑ n ∈ Finset.range (N+1), terms σ (profile r) n*z n)| ≤
      2*scale σ*(N:ℝ)^2*(2:ℝ)^(5*m^2)*(1/2:ℝ)^N := by
  rw [← Finset.sum_sub_distrib,Finset.sum_range_succ',terms,terms,sub_self,add_zero]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (Finset.sum_le_sum (fun j hj => term_delta hm σ r z hz
    (show j+1 ≤ N from Finset.mem_range.mp hj)))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring_nf
  exact le_rfl

theorem tail_term {m n : ℕ} (hm : 0 < m) (hn : 100*m^2 < n)
    (σ : ℝ) (r : Bits) (z : ℕ → ℝ) (hz : ∀ n : ℕ, 0 < n → |z n| ≤ (n:ℝ)*(m:ℝ)^n) :
    ‖terms σ (profile r) n*z n‖ ≤ scale σ * ((n:ℝ)*(1/2:ℝ)^n) := by
  have hh : 0 < n := by omega
  have hc := scale_pos σ
  have hw := weight_pos hh
  have hb := cap_bound σ (profile r) n
  rw [caps,if_neg hh.ne'] at hb
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul hb (hz n hh) (abs_nonneg _) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (tail_weight hm hn)
    (show 0 ≤ scale σ*n by positivity)]

theorem tail_error {m N : ℕ} (hm : 0 < m) (hN : 100*m^2 ≤ N)
    (σ : ℝ) (r : Bits) (z : ℕ → ℝ) (hz : ∀ n : ℕ, 0 < n → |z n| ≤ (n:ℝ)*(m:ℝ)^n) :
    |∑' i : ℕ, terms σ (profile r) (i+(N+1))*z (i+(N+1))| ≤
      scale σ * (((N:ℝ)+2)*(1/2:ℝ)^N) := by
  have hu := (tail_sum N).mul_left (scale σ)
  have hg (i : ℕ) := tail_term hm (show 100*m^2 < i+(N+1) by omega) σ r z hz
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hg hu.summable
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hg hu.summable).trans_eq hu.tsum_eq)

def E (σ : ℝ) (m N : ℕ) :=
  2*scale σ*((N:ℝ)^2*(2:ℝ)^(5*m^2)*(1/2:ℝ)^N+2*(N+2:ℝ)*(1/2:ℝ)^N)

theorem series_error {m N : ℕ} (hm : 0 < m) (hN : 100*m^2 ≤ N)
    (σ : ℝ) (r : Bits) (z : ℕ → ℝ) (hz : ∀ n : ℕ, 0 < n → |z n| ≤ (n:ℝ)*(m:ℝ)^n)
    (hs : Summable (fun n => terms σ (profile r) n*z n)) :
    |(∑ n ∈ Finset.range (N+1), terms σ (kept N r) n*z n) -
      (∑' n, terms σ (profile r) n*z n)| ≤ E σ m N := by
  rw [← hs.sum_add_tsum_nat_add (N+1),← sub_sub]
  refine (abs_sub _ _).trans ((add_le_add (head_error hm N σ r z hz)
    (tail_error hm hN σ r z hz)).trans ?_)
  have hc := scale_pos σ
  unfold E
  linarith only [show 0 ≤ scale σ*((N:ℝ)+2)*(1/2:ℝ)^N by positivity]
end Wits.Gaussian.Cutoff

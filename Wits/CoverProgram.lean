/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CoverBudget

@[expose] public section
/- The first integer n ≥ b with the coarse coefficient below 2^n
   supplies a finite list at internal index 6*n. -/
open Filter Topology
namespace Wits.Gaussian.Quad
open Search Cutoff Parameters
set_option maxHeartbeats 1400000
def actionTest (k : ℚ) {σ : ℚ} (hs : 0 < σ) (b n : ℕ) : Prop :=
  b ≤ n ∧ coverQ k σ (cutoffQ k hs (6*n)) < (2:ℚ)^n
instance (k : ℚ) {σ : ℚ} (hs : 0 < σ) (b n : ℕ) : Decidable (actionTest k hs b n) := by
  unfold actionTest;infer_instance

theorem large_budget (k : ℚ) {σ : ℚ} (hp : 0 < σ) :
    ∃ B : ℕ, ∀ n ≥ B, coverQ k σ (cutoffQ k hp (6*n)) < (2:ℚ)^n := by
  obtain ⟨L,hL⟩ := stopQ_exists k hp
  let A := (initialQ k σ)^2+4*L
  have ha : 0 < A := by unfold A initialQ;positivity
  have h (i : ℕ) : cutoffQ k hp i ^ 2 ≤ A*(i+1) := by
    obtain ⟨j,hj,_,hl⟩ := hL i
    have hi : stopQ k hp i ≤ j := Nat.find_min' (termination k hp i) hj
    apply le_trans _ hl
    unfold cutoffQ candidate
    gcongr
  have hg : Tendsto (fun n : ℕ => cutoffQ k hp (6*n)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b^2)] with n hn
    have hw : 6*n+1 ≤ cutoffQ k hp (6*n)^2 := (Nat.find_spec (termination k hp (6*n))).1
    nlinarith
  have hc : 0 < Real.log 2 / (7*A) := by positivity
  have hl := ((budgetSlow k σ _ hc).comp hg).eventually (gt_mem_nhds zero_lt_one)
  apply eventually_atTop.mp
  filter_upwards [hl,eventually_ge_atTop 1] with n h1 h2
  simp only [Function.comp_apply,neg_mul,Real.exp_neg,← div_eq_mul_inv] at h1
  rw [div_lt_iff₀ (Real.exp_pos _),one_mul] at h1
  rw [← Rat.cast_lt (K := ℝ),Rat.cast_pow,Rat.cast_ofNat]
  apply h1.trans_le
  rw [← Real.exp_log (show (0:ℝ)<2^n by positivity),Real.log_pow]
  apply Real.exp_le_exp.mpr
  have hd : (cutoffQ k hp (6*n) : ℝ)^2 ≤ 7*A*(n:ℝ) := by
    exact_mod_cast (show cutoffQ k hp (6*n)^2 ≤ 7*A*n by nlinarith [h (6*n)])
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hd (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

theorem test_exists (k : ℚ) {σ : ℚ} (hp : 0 < σ) (b : ℕ) :
    ∃ n, actionTest k hp b n := by
  obtain ⟨B,h⟩ := large_budget k hp
  exact ⟨max b B,le_max_left _ _,h _ (le_max_right _ _)⟩

def hit (k : ℚ) {σ : ℚ} (hp : 0 < σ) (b : ℕ) : ℕ := Nat.find (test_exists k hp b)
def coverIndex (k : ℚ) {σ : ℚ} (hp : 0 < σ) (b : ℕ) : ℕ := 6*hit k hp b
def coverList (k : ℚ) {σ : ℚ} (hp : 0 < σ) (b : ℕ) := listQ k hp (coverIndex k hp b)

theorem index_linear (k : ℚ) {σ : ℚ} (hp : 0 < σ) :
    ∃ C : ℕ, ∀ b : ℕ, 1 ≤ b → b ≤ coverIndex k hp b + 1 ∧ coverIndex k hp b + 1 ≤ C*b := by
  obtain ⟨B,h⟩ := large_budget k hp
  refine ⟨6*(B+1)+1,?_⟩
  intro b hb
  have h1 : b ≤ hit k hp b := (Nat.find_spec (test_exists k hp b)).1
  have h2 : hit k hp b ≤ (B+1)*b := Nat.find_min' (test_exists k hp b)
    ⟨by nlinarith,h _ (by nlinarith)⟩
  unfold coverIndex
  constructor <;> nlinarith

theorem action_program (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k)
    (hs : (σ:ℝ) = p.σ) (hp : 0 < σ) (b : ℕ) :
    (outputQ p hk hs hp).covers b (coverIndex k hp b) := by
  let w := schedule p hk hs hp
  let n := hit k hp b
  obtain ⟨hb,ht⟩ := Nat.find_spec (test_exists k hp b)
  rw [← Rat.cast_lt (K := ℝ),Rat.cast_pow,Rat.cast_ofNat] at ht
  have h : p.orderedModel.coverCoeff (w.m (6*n)) < (2:ℝ)^n :=
    (coverQ_ok p.orderedModel hk hs _).trans_lt ht
  apply (outputQ p hk hs hp).accepted_cover
  exact (w.below_shift n).trans_lt ((w.rate h).trans_le
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb) _))
end Wits.Gaussian.Quad

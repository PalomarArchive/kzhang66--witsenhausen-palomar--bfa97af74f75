/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WindowEstimate

@[expose] public section
/- Only the analytic size estimates enter the linear stage bound.
   We use the subsequence of stages q = 6n, and t = 2^(-3n).
   Coefficients are independent of the minimizing stream. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Cutoff
set_option maxHeartbeats 1100000

theorem coeff_slow (p : Parameters) : Slow (fun n : ℕ => p.coverCoeff n) := by
  have h : Slow (fun n : ℕ => ((n:ℝ)+2*p.σ)^4) := by
    simpa only [← pow_mul] using (Slow.linear.add (Slow.constant (2*p.σ))).sq.sq
  have h1 := ((Slow.constant 1).add ((Slow.constant 2).mul h)).mul Slow.linear
  have h2 := ((Slow.constant p.maxDensity).mul ((Slow.constant 2).mul Slow.linear)).add
    (Slow.constant (1/(2*p.k^2)))
  exact ((h1.mul h2).add (Slow.constant 8)).add (Slow.constant (2*p.tailFactor))

namespace Plan
variable {p : Parameters} (w : p.Plan)

theorem stage_exponent {n : ℕ} (hn : 1 ≤ n) :
    Real.log 2 / (7*w.A) * (w.m (6*n) : ℝ)^2 ≤ (n:ℝ)*Real.log 2 := by
  have ha := w.pos
  have h : (w.m (6*n) : ℝ)^2 ≤ 7*w.A*(n:ℝ) := by
    exact_mod_cast (show w.m (6*n)^2 ≤ 7*w.A*n by
      have h0 : w.m (6*n)^2 ≤ w.A*(6*n+1) := w.linear (6*n)
      nlinarith)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

theorem eventual_coeff :
    ∀ᶠ n : ℕ in atTop, p.coverCoeff (w.m (6*n)) < (2:ℝ)^n := by
  have ha := w.pos
  have hc : 0 < Real.log 2 / (7*w.A) := by positivity
  have hn : Tendsto (fun n : ℕ => 6*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 6*n;omega) tendsto_id
  have hl := ((p.coeff_slow _ hc).comp (w.large_m.comp hn)).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hl,eventually_ge_atTop 1] with n h1 h2
  simp only [Function.comp_apply,neg_mul,Real.exp_neg,← div_eq_mul_inv] at h1
  rw [div_lt_iff₀ (Real.exp_pos _),one_mul] at h1
  apply h1.trans_le
  rw [← Real.exp_log (show (0:ℝ)<2^n by positivity),Real.log_pow]
  exact Real.exp_le_exp.mpr (w.stage_exponent h2)

def shift (n : ℕ) : ℝ := (1/2:ℝ)^(3*n)
theorem shift_estimates (n : ℕ) :
    0 < shift n ∧ shift n ≤ 1 ∧ η (6*n) ≤ shift n ^ 2 := by
  unfold shift η
  rw [← pow_mul]
  exact ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num),
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)⟩

theorem rate {n : ℕ} (hc : p.coverCoeff (w.m (6*n)) < (2:ℝ)^n) :
    p.coverCoeff (w.m (6*n))*shift n < ((1/2:ℝ)^n)^2 := by
  apply (mul_lt_mul_of_pos_right hc (shift_estimates n).1).trans_eq
  rw [shift,show 3*n = n+n*2 by omega,pow_add,← mul_assoc,
    ← mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow,one_mul,pow_mul]

def stageOK (b n : ℕ) :=
  b ≤ n ∧ p.coverCoeff (w.m (6*n))*shift n < ((1/2:ℝ)^b)^2

theorem cover_stages :
    ∃ C : ℕ, ∀ b : ℕ, 1 ≤ b → ∃ n : ℕ, w.stageOK b n ∧ 6*n+1 ≤ C*b := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp w.eventual_coeff
  refine ⟨6*(B+1)+1,?_⟩
  intro b hb
  let n := (B+1)*b
  have hn : B ≤ n := by unfold n;nlinarith
  have hs : b ≤ n := by unfold n;nlinarith
  refine ⟨n,⟨hs,(w.rate (hB n hn)).trans_le ?_⟩,by unfold n;nlinarith⟩
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs) _

namespace Output
variable {w} (a : w.Output)

theorem common_error {n b : ℕ} (hc : w.stageOK b n) {r : Bits} (hr : p.F r = p.optimum) :
    p.mse (via a.e a.S (6*n) r) (via a.e a.h (6*n) r) (p.T r) (p.d r) < ((1/2:ℝ)^b)^2 := by
  obtain ⟨_,_,he⟩ := a.eval (6*n) r
  obtain ⟨h1,h2,h3⟩ := shift_estimates n
  exact (p.cover_estimate (w.cutoff_checks _) he hr (a.approximation.sig _ _)
    (a.approximation.recv _ _) h1 h2 h3).trans_lt hc.2

theorem covers_all {n b : ℕ} (hc : w.stageOK b n) (T d : ℝ → ℝ)
    (ht : Admissible p.source T d) (ho : p.cost T d = p.optimum) :
    ∃ r ∈ retained a.e (6*n), Grid.RationalStep (a.S (6*n) r) ∧
      Grid.RationalStep (a.h (6*n) r) ∧ Admissible p.source (a.S (6*n) r) (a.h (6*n) r) ∧
      p.act (a.S (6*n) r) (a.h (6*n) r) T d < (1/2:ℝ)^b := by
  obtain ⟨s,hr,he⟩ := p.exact_optimal_rep ht ho
  have hm : a.e.best s := by rw [Data.best,a.obj]; exact (p.best_iff s).mpr hr
  have ha := a.approximation.adm (6*n) s
  refine ⟨_,retained_trunc a.e (a.e.pass_best (6*n) hm),(a.finite _ _).1,(a.finite _ _).2,
    ha,(p.act_le ha ht).trans_lt ((Real.sqrt_lt' (by positivity)).mpr ?_)⟩
  rw [p.mse_same he]
  exact a.common_error hc hr
end Output
end Plan
end Wits.Gaussian.Parameters

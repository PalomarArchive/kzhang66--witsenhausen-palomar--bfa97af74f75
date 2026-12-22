/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Program

@[expose] public section
/- A rational action-error stopping budget for the very same grids.
   Replace the maximum Gaussian density by the elementary bound 1/σ. -/
open Filter Topology
namespace Wits.Gaussian.Quad
open Search Cutoff Parameters
set_option maxHeartbeats 1300000
def growthQ (k σ : ℚ) := (2+2*(σ+1))/k+1/k+1+(2*(σ+1)+1)
def majorQ (c : ℚ) := (4+2*c)*1^2+(2*c+c^2)
def outsideQ (k σ : ℚ) :=
  let b := growthQ k σ
  let e := majorQ b + ((4+2*b)*(2*majorQ b + 2*1^2)+(2*b+b^2))
  4*e*(17*(1+1/k^2))
def coverQ (k σ : ℚ) (m : ℕ) :=
  (1+2*((m:ℚ)+2*σ)^4)*m*(σ⁻¹*(2*m)+1/(2*k^2))+8+2*outsideQ k σ

theorem density_coarse (p : Parameters) : p.maxDensity ≤ p.σ⁻¹ := by
  unfold maxDensity
  have := p.hs
  apply (inv_le_inv₀ (by positivity) p.hs).mpr
  apply Real.le_sqrt_of_sq_le
  exact le_mul_of_one_le_left (sq_nonneg p.σ) (by linarith [Real.pi_gt_three])

theorem outsideQ_eq (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k) (hs : (σ:ℝ) = p.σ) :
    (outsideQ k σ:ℝ) = p.tailFactor := by
  unfold outsideQ growthQ majorQ tailFactor growthCap D outsideFactor envelope major
  push_cast
  rw [hk,hs]

theorem coverQ_ok (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k) (hs : (σ:ℝ) = p.σ) (m : ℕ) :
    p.coverCoeff m ≤ (coverQ k σ m:ℝ) := by
  have hi := p.multiplier_nn (Nat.cast_nonneg m)
  unfold coverQ
  push_cast
  rw [outsideQ_eq p hk hs,hk,hs,coverCoeff]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (density_coarse p) (by positivity)) le_rfl) hi) le_rfl) le_rfl

theorem budgetSlow (k σ : ℚ) : Slow (fun m : ℕ => (coverQ k σ m:ℝ)) := by
  have h : Slow (fun n : ℕ => ((n:ℝ)+2*σ)^4) := by
    simpa only [← pow_mul] using (Slow.linear.add (Slow.constant (2*(σ:ℝ)))).sq.sq
  have h1 := ((Slow.constant 1).add ((Slow.constant 2).mul h)).mul Slow.linear
  have h2 := ((Slow.constant (σ:ℝ)⁻¹).mul ((Slow.constant 2).mul Slow.linear)).add
    (Slow.constant (1/(2*(k:ℝ)^2)))
  unfold coverQ
  push_cast
  exact ((h1.mul h2).add (Slow.constant 8)).add (Slow.constant _)

theorem coverQ_eventual {p : Parameters} (w : p.Plan) (k σ : ℚ) :
    ∀ᶠ n : ℕ in atTop, coverQ k σ (w.m (6*n)) < (2:ℚ)^n := by
  have ha := w.pos
  have hc : 0 < Real.log 2 / (7*w.A) := by positivity
  have hn : Tendsto (fun n : ℕ => 6*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 6*n;omega) tendsto_id
  have hl := ((budgetSlow k σ _ hc).comp (w.large_m.comp hn)).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hl,eventually_ge_atTop 1] with n h1 h2
  simp only [Function.comp_apply,neg_mul,Real.exp_neg,← div_eq_mul_inv] at h1
  rw [div_lt_iff₀ (Real.exp_pos _),one_mul] at h1
  rw [← Rat.cast_lt (K := ℝ),Rat.cast_pow,Rat.cast_ofNat]
  apply h1.trans_le
  rw [← Real.exp_log (show (0:ℝ)<2^n by positivity),Real.log_pow]
  exact Real.exp_le_exp.mpr (w.stage_exponent h2)
end Wits.Gaussian.Quad

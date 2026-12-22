/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FiniteEvaluation

@[expose] public section
/- C.1. Elementary closure properties of polynomial/exponential
   majorants. The target inequalities include extra slack for interval
   comparisons, uniformly in the positive stage number. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Cutoff
set_option maxHeartbeats 1000000
def Slow (f : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → Tendsto (fun m => f m*Real.exp (-c*(m:ℝ)^2)) atTop (𝓝 0)
def Decay (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, f m ≤ Real.exp (-c*(m:ℝ)^2)

variable {f g : ℕ → ℝ}
theorem Slow.constant (u : ℝ) : Slow (fun _ => u) := by
  intro c hc
  have h : Tendsto (fun n : ℕ => c*(n:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hh := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).const_mul u
  simpa only [Function.comp_def,neg_mul,mul_zero] using hh

theorem Slow.linear : Slow (fun n => (n:ℝ)) := by
  intro c hc
  have h : Tendsto (fun n : ℕ => c*(n:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h).div_const c
  rw [zero_div] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply,pow_one,neg_mul]
  rw [le_div_iff₀ hc]
  have hh' : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' hc.le)
    (Real.exp_pos (-(c*(n:ℝ)^2))).le]

theorem Slow.add (h : Slow f) (k : Slow g) : Slow (fun i => f i + g i) := by
  intro c hc
  simpa only [add_mul,add_zero] using (h c hc).add (k c hc)

theorem Slow.mul (h : Slow f) (k : Slow g) : Slow (fun i => f i*g i) := by
  intro c hc
  have ht := (h (c/2) (half_pos hc)).mul (k (c/2) (half_pos hc))
  rw [mul_zero] at ht
  apply ht.congr'
  refine .of_forall fun i => ?_
  dsimp
  rw [mul_mul_mul_comm,← Real.exp_add]
  ring_nf

theorem Slow.sq (h : Slow f) : Slow (fun i => f i^2) := by
  simpa only [pow_two] using h.mul h

theorem slow_decay {c : ℝ} (hc : 0 < c) (hg : Slow g)
    (hh : ∀ᶠ i : ℕ in atTop, f i ≤ g i*Real.exp (-c*(i:ℝ)^2)) : Decay f := by
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hh,(hg _ (half_pos hc)).eventually (ge_mem_nhds zero_lt_one)] with i h1 h2
  apply h1.trans
  have hl := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(c/2)*(i:ℝ)^2)).le
  rw [mul_assoc,← Real.exp_add,one_mul] at hl
  rwa [show -(c/2)*(i:ℝ)^2 + -(c/2)*(i:ℝ)^2 = -c*(i:ℝ)^2 by ring] at hl

theorem Decay.add (h : Decay f) (k : Decay g) : Decay (fun i => f i+g i) := by
  obtain ⟨a,ha,hf⟩ := h
  obtain ⟨b,hb,hg⟩ := k
  apply slow_decay (lt_min ha hb) (Slow.constant 2)
  filter_upwards [hf,hg] with i h1 h2
  rw [two_mul]
  apply add_le_add (h1.trans _) (h2.trans _)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg _))

theorem Decay.threshold (h : Decay f) :
    ∃ L : ℕ, 0 < L ∧ ∀ q m : ℕ, L*(q+1) ≤ m^2 → f m ≤ Parameters.tau q/2 := by
  obtain ⟨c,hc,hf⟩ := h
  obtain ⟨K,hK⟩ := eventually_atTop.mp hf
  obtain ⟨C,hC⟩ := exists_nat_gt (12/c)
  let L := (K+1)^2+C
  have hL : C ≤ L := Nat.le_add_left _ _
  refine ⟨L,by unfold L; positivity,?_⟩
  intro q m hm
  have h1 : L ≤ m^2 := (Nat.le_mul_of_pos_right L (Nat.succ_pos q)).trans hm
  have h2 : K ≤ m := by unfold L at h1; nlinarith
  have h3 : (C:ℝ)*((q:ℝ)+1) ≤ (m:ℝ)^2 := by
    exact_mod_cast (Nat.mul_le_mul_right (q+1) hL).trans hm
  have h4 : 12*((q:ℝ)+1) ≤ c*(m:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_left h3 hc.le,
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hC).le (show 0 ≤ (q:ℝ)+1 by positivity)]
  have ht : Real.exp (-c*(m:ℝ)^2) ≤ (1/2:ℝ)^(q+12) := by
    rw [one_div_pow,one_div,← Real.exp_log (show 0 < (2:ℝ)^(q+12) by positivity),
      ← Real.exp_neg,Real.log_pow,Real.exp_le_exp]
    push_cast
    have hh : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  refine (hK m h2).trans (ht.trans ?_)
  rw [Parameters.tau,Search.η,show q+12 = q+4+8 by omega,pow_add _ (q+4)]
  linarith [show 0 < (1/2:ℝ)^(q+4) by positivity]
end Wits.Gaussian.Cutoff

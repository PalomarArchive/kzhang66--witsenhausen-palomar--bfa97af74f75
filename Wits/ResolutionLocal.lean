/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionTail
public import Wits.ResolutionVariation

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

variable {N i : ℕ} {lo hi v y c A : ℝ} {f g : ℝ → ℝ}
theorem product_bound (hl : lo ≤ v) (hh : v ≤ hi) (y c : ℝ) :
    y*(v-c) ≤ (hi-lo)/4*(y^2+1)+((hi+lo)/2-c)*y := by
  rcases le_total 0 y with h|h
  · linarith only [mul_le_mul_of_nonneg_left hh h,
      mul_nonneg (sub_nonneg.mpr (hl.trans hh)) (sq_nonneg (y-1))]
  linarith only [mul_le_mul_of_nonpos_left hl h,
    mul_nonneg (sub_nonneg.mpr (hl.trans hh)) (sq_nonneg (y+1))]

theorem cell_nonempty (h : i < N) : (cell N i).Nonempty := by
  have hn : 0 < N := Nat.zero_lt_of_lt h
  by_contra hh
  have he := cell_mass h
  rw [Set.not_nonempty_iff_eq_empty.mp hh,measureReal_empty] at he
  exact (by positivity : (0:ℝ) < 1/N).ne he

theorem step_price (hg : Integrable g noise) (h : i < N)
    (hl : ∀ x ∈ cell N i, lo ≤ f x ∧ f x ≤ hi)
    (h1 : ∀ x ∈ cell N i, g x ≤ (x-avg N i)*(f x-c)) :
    (∫ x in cell N i, g x ∂noise) ≤ 1/(2*N)*(hi-lo) := by
  have hd : lo ≤ hi := by
    obtain ⟨x,hx⟩ := cell_nonempty h
    exact (hl x hx).1.trans (hl x hx).2
  let C := (hi-lo)/4
  let B := (hi+lo)/2-c
  have hn : 0 ≤ C := div_nonneg (sub_nonneg.mpr hd) (by norm_num)
  obtain ⟨hv,he⟩ := variance_cell h
  have hu : Integrable (fun x => (x-avg N i)^2+1) noise := hv.add (integrable_const _)
  have hm : Integrable (fun x => x-avg N i) noise := Remote.centered_noise.1.sub (integrable_const _)
  have hb : Integrable (fun x => C*((x-avg N i)^2+1)+B*(x-avg N i)) noise :=
    (hu.const_mul _).add (hm.const_mul _)
  apply (setIntegral_mono_on hg.integrableOn hb.integrableOn (cell_meas N i)
    (fun x hx => (h1 x hx).trans (product_bound (hl x hx).1 (hl x hx).2 _ _))).trans
  rw [integral_add (hu.const_mul _).integrableOn (hm.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,mean_cancel h,integral_add hv.integrableOn
      (integrable_const _),setIntegral_const,smul_eq_mul,cell_mass h,mul_one,mul_zero,add_zero]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left he (1/(N:ℝ))) hn)
  unfold C
  apply le_of_eq
  ring

theorem compact_price (hN : 2 ≤ N) (hg : Integrable g noise)
    (hm : Monotone f) (hf : ∀ x, |f x| ≤ A)
    (he : ∀ i < N, ∃ c, ∀ x ∈ cell N i, g x ≤ (x-avg N i)*(f x-c)) :
    (∫ x, g x ∂noise) ≤ A/N := by
  have h0 : 0 < N := by omega
  rw [show A/(N:ℝ) = 1/(2*N:ℝ)*(2*A) by ring]
  apply step_sum (f := f) (by positivity) hf hg h0
  intro i hi
  obtain ⟨c,hc⟩ := he i hi
  exact step_price hg hi (fun _ hx => bracket hm hf hx) hc

end Wits.Gaussian.Resolution

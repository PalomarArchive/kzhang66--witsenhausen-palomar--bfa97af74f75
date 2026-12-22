/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideOriginal

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}

def signalFrac (s x : ℝ) := s / √(1+(s+x)^2)
def vectorPrice (p : Parameters) (P : ℝ) :=
  p.k^2 * P + max (signalFrac p.σ (√P) - √P) 0 ^ 2
def vectorFloor (p : Parameters) :=
  (p.σ^2 / (1+(p.σ+1)^2)) / (1+p.k^2)

theorem vector_lower (p : Parameters) (hx : 0 ≤ x) :
    p.k^2*vectorFloor p ≤ vectorPrice p x := by
  let b := signalFrac p.σ 1
  have h := p.hs
  have hk := p.Kpos
  have hb : b ≤ 1 := by
    unfold b signalFrac
    rw [div_le_iff₀ (by positivity),one_mul]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have h1 : b-√x ≤ max (signalFrac p.σ (√x)-√x) 0 := by
    rcases le_total (√x) 1 with ha|ha
    · apply le_trans _ (le_max_left _ _)
      rw [sub_le_sub_iff_right]
      unfold b signalFrac
      exact div_le_div_of_nonneg_left h.le (by positivity) (Real.sqrt_le_sqrt
        (by nlinarith [Real.sqrt_nonneg x]))
    · exact le_trans (by linarith) (le_max_right _ _)
  have h2 : b^2 = p.σ^2 / (1+(p.σ+1)^2) := by
    unfold b signalFrac
    rw [div_pow,Real.sq_sqrt (by positivity)]
  unfold vectorPrice vectorFloor
  rw [← h2,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h3 := pow_le_pow_left₀ (by unfold b signalFrac; positivity : 0 ≤ b)
    (sub_le_iff_le_add.mp h1) 2
  generalize max (signalFrac p.σ (√x)-√x) 0 = z at *
  conv_rhs => lhs; lhs; rhs; rw [← Real.sq_sqrt hx]
  nlinarith only [mul_le_mul_of_nonneg_left h3 hk.le,sq_nonneg (p.k^2*√x-z)]

theorem sigma_grows (hp : broad P) : Tendsto (fun n => (P n).σ) atTop atTop := by
  apply tendsto_atTop_mono' _ _ hp.2
  filter_upwards [(regime hp).large.eventually (eventually_ge_atTop 1)] with n hn
  exact div_le_self (P n).hs.le hn

theorem vector_floor_limit (hp : broad P) :
    Tendsto (fun n => vectorFloor (P n)) atTop (𝓝 1) := by
  have h0 := (sigma_grows hp).const_div_atTop 1
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).div
    ((h0.pow 2).add ((h0.const_add 1).pow 2)) (by norm_num)
  have h2 := h1.div ((hp.1.pow 2).const_add 1) (by norm_num)
  norm_num only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,one_pow,zero_add,
    div_one] at h2
  apply h2.congr
  intro n
  have h := (P n).hs
  try simp only [Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply]
  unfold vectorFloor
  field_simp

theorem dimension_comparison (hp : broad P) {V : ℕ → ℝ}
    (hv : ∀ n, sInf (vectorPrice (P n) '' Ici 0) ≤ V n ∧ V n ≤ (P n).k^2) :
    Tendsto (fun n => V n/(P n).k^2) atTop (𝓝 1) ∧
    Tendsto (fun n => ((P n).optimum/V n)/Real.log (1/(P n).k)) atTop (𝓝 (4/3)) := by
  have hh : Tendsto (fun n => V n/(P n).k^2) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (vector_floor_limit hp)
      tendsto_const_nhds (fun n => ?_) (fun n => ?_)
    · rw [le_div_iff₀ (P n).Kpos,mul_comm]
      apply le_trans _ (hv n).1
      apply le_csInf ((nonempty_Ici).image _)
      rintro _ ⟨x,hx,rfl⟩
      exact vector_lower _ hx
    exact (div_le_one (P n).Kpos).mpr (hv n).2
  refine ⟨hh,?_⟩
  choose T ht using fun n => Gain.canonical_exists (P n)
  have hu := ((theorem_3_3 hp ht).1).div hh one_ne_zero
  rw [div_one] at hu
  apply hu.congr
  intro n
  rw [Pi.div_apply]
  calc
    _ = (P n).optimum/V n/Real.log (1/(P n).k) * ((P n).k^2/(P n).k^2) := by
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    _ = _ := by rw [div_self (P n).Kpos.ne',mul_one]

end Wits.Gaussian.Wide

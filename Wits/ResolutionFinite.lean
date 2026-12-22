/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionWork
public import Wits.ResolutionCaps
public import Wits.BoxMoment

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open TableBound
variable {p : Parameters} {S h : ℝ → ℝ} {N : ℕ} {x y : ℝ}

theorem bell_pos (y : ℝ) : 0 < bell y := by
  rw [bell_eq];unfold Quad.shape unitFactor;positivity

theorem density_min (p : Parameters) {x y : ℝ} (h : |x| ≤ p.σ*y) :
    bell y/p.σ ≤ dens p x := by
  have hs := p.hs
  have ht := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs,mul_pow] at ht
  simp only [dens,gaussianPDFReal,NNReal.coe_mk,sub_zero,TableBound.bell,NNReal.coe_one,mul_one]; erw [NNReal.coe_mk]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_sq hs.le]
  rw [mul_inv,div_eq_mul_inv,mul_right_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [ht]

theorem central_control (p : Parameters) : control p (-p.σ) p.σ (12*p.σ) := by
  intro x hx v hv
  have hs := p.hs
  have h1 : |x| ≤ p.σ := abs_le.mpr hx
  have h2 : |v-x| ≤ 7/3*p.σ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith only [hv,sq_nonneg p.σ,sq_le_sq' hx.1 hx.2]
  have h3 := abs_add_le (v-x) x
  rw [sub_add_cancel] at h3
  linarith

theorem alphabet_floor (ha : Admissible p.source S h) (hN : 0 < N) (hl : levels N S) :
    2*bell 1/(3*(1+(13+144*p.σ^2)/p.k^2))*(p.k^2*p.σ^2/(N:ℝ)^2) ≤
      p.cost S h - p.optimum := by
  have hs := p.hs
  have hσ : -p.σ ≤ p.σ := by linarith
  have hb := bell_pos 1
  have hd := D_pos p (12*p.σ)
  obtain ⟨L,m,hi,hn,he,hh⟩ := squared_loss ha hσ (central_control p)
    (div_nonneg hb.le hs.le) (fun x hx => density_min p (by rw [mul_one];exact abs_le.mpr hx))
  apply le_trans _ ((cap_floor hσ hi hn (by positivity : 0 ≤ bell 1/p.σ*(p.k^2/D p (12*p.σ))) hN hl m hh).trans he)
  apply le_of_eq
  rw [show 1+(13+144*p.σ^2)/p.k^2 = D p (12*p.σ) by unfold D;ring]
  field_simp;ring

theorem eq_finite_lower (p : Parameters) (hN : 1 ≤ N) :
    2*bell 1/(3*(1+(13+144*p.σ^2)/p.k^2))*(p.k^2*p.σ^2/(N:ℝ)^2) ≤
      p.JN N-p.optimum := by
  rw [le_sub_iff_add_le]
  apply le_csInf
  · exact ⟨_,_,_,p.zero_policy.1,⟨{0},by simpa using hN,by simp⟩,rfl⟩
  rintro _ ⟨S,h,ha,hl,rfl⟩
  exact le_sub_iff_add_le.mp (alphabet_floor ha hN hl)

end Wits.Gaussian.Resolution

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionAllowance

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open TableBound
def s : ℝ := Real.sqrt 3
theorem s_sq : s^2 = 3 := Real.sq_sqrt (by norm_num)
theorem sp : 0 < s := by unfold s;positivity

def width (p : Parameters) := 2*p.σ*s
def box (p : Parameters) := 2*p.σ*unitFactor+p.σ*s
def w (p : Parameters) (v : ℝ) := bell (max 0 ((|v|-2*p.σ)/width p))
def Wt (p : Parameters) (v : ℝ) := ∫ z in (0:ℝ)..v, w p z
theorem width_pos (p : Parameters) : 0 < width p := by
  have := p.hs;have := sp;unfold width;positivity
theorem w_cont (p : Parameters) : Continuous (w p) := by unfold w bell gaussianPDFReal;fun_prop
theorem w_pos (p : Parameters) (v : ℝ) : 0 < w p v := bell_pos _
theorem wt_mono (p : Parameters) : Monotone (Wt p) :=
  (strictMono_of_deriv_pos (fun x => by
    rw [show deriv (Wt p) x = w p x from (primitive (w_cont p) 0 x).deriv]
    exact w_pos p x)).monotone
theorem wt_odd (p : Parameters) (y : ℝ) : Wt p (-y) = -Wt p y := by
  have he := intervalIntegral.integral_comp_neg (w p) (a := 0) (b := y)
  have h (x : ℝ) : w p (-x) = w p x := by unfold w;rw [abs_neg]
  simp_rw [h] at he
  rw [neg_zero] at he
  unfold Wt
  rw [intervalIntegral.integral_symm,← he]
theorem wt_hi (p : Parameters) (v : ℝ) : Wt p v ≤ box p := by
  have hs := p.hs
  have hp := width_pos p
  let a := 2*p.σ
  have ha : 0 ≤ a := by unfold a;positivity
  let P := fun z => width p*F ((z-a)/width p)
  have hD (x : ℝ) (hx : a ≤ x) : HasDerivAt P (w p x) x := by
    have h := ((F_deriv ((x-a)/width p)).comp x
      (((hasDerivAt_id' x).sub_const a).div_const (width p))).const_mul (width p)
    unfold w
    rw [abs_of_nonneg (ha.trans hx),max_eq_right (div_nonneg (sub_nonneg.mpr hx) hp.le)]
    convert h using 1
    · rfl
    field_simp
  have he : Wt p a = 2*p.σ*unitFactor := by
    unfold Wt
    have he : (∫ z in (0:ℝ)..a, w p z) = ∫ _ in (0:ℝ)..a, unitFactor := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ha]
      intro t ht
      rw [w,abs_of_nonneg ht.1,max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ht.2) hp.le),bell_eq,Quad.shape]
      norm_num
    rw [he,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  rcases le_total v a with h|h
  · exact (wt_mono p h).trans (he.le.trans (le_add_of_nonneg_right (mul_nonneg hs.le sp.le)))
  have hf : Wt p v = Wt p a + (P v-P a) := by
    unfold Wt
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P) (a := a) (b := v)
      (fun x hx => hD x (by rw [uIcc_of_le h] at hx;exact hx.1)) ((w_cont p).intervalIntegrable _ _)]
    exact (intervalIntegral.integral_add_adjacent_intervals ((w_cont p).intervalIntegrable _ _)
      ((w_cont p).intervalIntegrable _ _)).symm
  rw [hf,he]
  unfold P box
  rw [sub_self,zero_div,F_zero]
  have ht := mul_le_mul_of_nonneg_left (F_range ((v-a)/width p)).2.le hp.le
  unfold width at *
  linarith only [ht]
theorem wt_bound (p : Parameters) (v : ℝ) : |Wt p v| ≤ box p := by
  have hn := wt_hi p (-v)
  rw [wt_odd] at hn
  exact abs_le.mpr ⟨by linarith,wt_hi p v⟩

end Wits.Gaussian.Resolution

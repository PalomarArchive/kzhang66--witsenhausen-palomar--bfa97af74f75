/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Moments

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Central
open Transfer
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
/- Algebraic certificate for the Gaussian expectation in Appendix B.
   q is a degree-twelve trial polynomial for the reciprocal. -/
def q (z : ℝ) :=
  (107635475995-84333807175*z^2+26079635125*z^4-3614126875*z^6+
      237465625*z^8-7140625*z^10+78125*z^12)/53611612273

def poly (z : ℝ) :=
  (2762745813863755710904/2874204970510484226529)*z^0 +
  (-5346436341605190058510/2874204970510484226529)*z^2 +
  (6344163985269078661900/2874204970510484226529)*z^4 +
  (-4417269880775235717250/2874204970510484226529)*z^6 +
  (1866370804690774840000/2874204970510484226529)*z^8 +
  (-499831423286995693750/2874204970510484226529)*z^10 +
  (87776345601522437500/2874204970510484226529)*z^12 +
  (-10331328603415468750/2874204970510484226529)*z^14 +
  (822902837884375000/2874204970510484226529)*z^16 +
  (-44198684066406250/2874204970510484226529)*z^18 +
  (1568310507812500/2874204970510484226529)*z^20 +
  (-35058496093750/2874204970510484226529)*z^22 +
  (445312500000/2874204970510484226529)*z^24 +
  (-2441406250/2874204970510484226529)*z^26

theorem poly_formula (z : ℝ) :
    poly z = 0.4*(2*q z-(z^2+0.4)*(q z)^2) := by unfold poly q;ring

theorem poly_sq (z : ℝ) :
    0.4 - (z^2+0.4)*poly z = 0.4*(1-(z^2+0.4)*q z)^2 := by
  rw [poly_formula];ring

theorem minorant (z e : ℝ) :
    4*poly z - 2 ≤ 2+4*z*e+(z^2+0.4)*e^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < z^2+0.4 by positivity)
  linarith only [poly_sq z,sq_nonneg ((z^2+0.4)*e+2*z),sq_nonneg (1-(z^2+0.4)*q z)]

theorem poly_moment :
    Integrable poly noise ∧ (∫ z, poly z ∂noise) = 26530712178/53611612273 := by
  have m0 : (∫ z : ℝ, z^0 ∂noise) = 1 := by simp
  have i0 := (noise_int 0).const_mul (2762745813863755710904/2874204970510484226529:ℝ)
  have m2 : (∫ z : ℝ, z^2 ∂noise) = 1 := by
    rw [noise_rec 0,m0];norm_num
  have i1 := i0.add ((noise_int 2).const_mul (-5346436341605190058510/2874204970510484226529:ℝ))
  have m4 : (∫ z : ℝ, z^4 ∂noise) = 3 := by
    rw [noise_rec 2,m2];norm_num
  have i2 := i1.add ((noise_int 4).const_mul (6344163985269078661900/2874204970510484226529:ℝ))
  have m6 : (∫ z : ℝ, z^6 ∂noise) = 15 := by
    rw [noise_rec 4,m4];norm_num
  have i3 := i2.add ((noise_int 6).const_mul (-4417269880775235717250/2874204970510484226529:ℝ))
  have m8 : (∫ z : ℝ, z^8 ∂noise) = 105 := by
    rw [noise_rec 6,m6];norm_num
  have i4 := i3.add ((noise_int 8).const_mul (1866370804690774840000/2874204970510484226529:ℝ))
  have m10 : (∫ z : ℝ, z^10 ∂noise) = 945 := by
    rw [noise_rec 8,m8];norm_num
  have i5 := i4.add ((noise_int 10).const_mul (-499831423286995693750/2874204970510484226529:ℝ))
  have m12 : (∫ z : ℝ, z^12 ∂noise) = 10395 := by
    rw [noise_rec 10,m10];norm_num
  have i6 := i5.add ((noise_int 12).const_mul (87776345601522437500/2874204970510484226529:ℝ))
  have m14 : (∫ z : ℝ, z^14 ∂noise) = 135135 := by
    rw [noise_rec 12,m12];norm_num
  have i7 := i6.add ((noise_int 14).const_mul (-10331328603415468750/2874204970510484226529:ℝ))
  have m16 : (∫ z : ℝ, z^16 ∂noise) = 2027025 := by
    rw [noise_rec 14,m14];norm_num
  have i8 := i7.add ((noise_int 16).const_mul (822902837884375000/2874204970510484226529:ℝ))
  have m18 : (∫ z : ℝ, z^18 ∂noise) = 34459425 := by
    rw [noise_rec 16,m16];norm_num
  have i9 := i8.add ((noise_int 18).const_mul (-44198684066406250/2874204970510484226529:ℝ))
  have m20 : (∫ z : ℝ, z^20 ∂noise) = 654729075 := by
    rw [noise_rec 18,m18];norm_num
  have i10 := i9.add ((noise_int 20).const_mul (1568310507812500/2874204970510484226529:ℝ))
  have m22 : (∫ z : ℝ, z^22 ∂noise) = 13749310575 := by
    rw [noise_rec 20,m20];norm_num
  have i11 := i10.add ((noise_int 22).const_mul (-35058496093750/2874204970510484226529:ℝ))
  have m24 : (∫ z : ℝ, z^24 ∂noise) = 316234143225 := by
    rw [noise_rec 22,m22];norm_num
  have i12 := i11.add ((noise_int 24).const_mul (445312500000/2874204970510484226529:ℝ))
  have m26 : (∫ z : ℝ, z^26 ∂noise) = 7905853580625 := by
    rw [noise_rec 24,m24];norm_num
  have i13 := i12.add ((noise_int 26).const_mul (-2441406250/2874204970510484226529:ℝ))
  refine ⟨i13,?_⟩
  unfold poly
  simp only [Pi.add_def] at i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12
  rw [integral_add i12 ((noise_int 26).const_mul _)]
  rw [integral_add i11 ((noise_int 24).const_mul _)]
  rw [integral_add i10 ((noise_int 22).const_mul _)]
  rw [integral_add i9 ((noise_int 20).const_mul _)]
  rw [integral_add i8 ((noise_int 18).const_mul _)]
  rw [integral_add i7 ((noise_int 16).const_mul _)]
  rw [integral_add i6 ((noise_int 14).const_mul _)]
  rw [integral_add i5 ((noise_int 12).const_mul _)]
  rw [integral_add i4 ((noise_int 10).const_mul _)]
  rw [integral_add i3 ((noise_int 8).const_mul _)]
  rw [integral_add i2 ((noise_int 6).const_mul _)]
  rw [integral_add i1 ((noise_int 4).const_mul _)]
  rw [integral_add i0 ((noise_int 2).const_mul _)]
  simp only [integral_const_mul,m0,m2,m4,m6,m8,m10,m12,m14,m16,m18,m20,m22,m24,m26]
  norm_num

theorem reciprocal :
    0.49 < ∫ z : ℝ, 0.4/(z^2+0.4) ∂noise := by
  have hm : Integrable (fun z : ℝ => 0.4/(z^2+0.4)) noise := by
    apply (integrable_const (μ := noise) (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg z]
  apply lt_of_lt_of_le _ (integral_mono poly_moment.1 hm (fun z => ?_))
  · rw [poly_moment.2];norm_num
  rw [le_div_iff₀ (by positivity)]
  linarith only [poly_sq z, sq_nonneg (1-(z^2+0.4)*q z)]
end Wits.Gaussian.Central

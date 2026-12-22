/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageClash
public import Wits.StageBlend

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Stage
open Parameters TableBound Transfer Wide
set_option maxHeartbeats 1050000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}
variable {c s l o α ρ β R₀ : ℝ}
open Real (exp log arctan)

theorem noisewt (f : ℝ → ℝ) {B : Set ℝ} (hm : MeasurableSet B) :
    (∫ z in B, f z ∂noise) = ∫ z in B, f z * bell z := by
  rw [← integral_indicator hm,noise,integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ B <;> simp [hz,smul_eq_mul,bell,mul_comm]

theorem slide (f : ℝ → ℝ) (hl : l ≤ u) (d : ℝ) :
    (∫ z in Ioc (l-d) (u-d), f z) = ∫ z in Ioc l u, f (z-d) := by
  rw [← intervalIntegral.integral_of_le hl,intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_of_le (sub_le_sub_right hl d)]

def err (h : ℝ → ℝ) (u z : ℝ) := (u-h (u+z))^2

theorem pair_value (hd : 0 < d) (t x : ℝ) {z : ℝ} (hz : z ∈ Ico 0 d) :
    err (channel d t) (lattice d t x) z = blend d z ^ 2 ∧
    err (channel d t) (lattice d t x) (z-d) = (d-blend d z)^2 := by
  have h1 := Int.floor_eq_zero_iff.mpr (show z/d ∈ Ico (0:ℝ) 1 from
    ⟨div_nonneg hz.1 hd.le,(div_lt_one hd).mpr hz.2⟩)
  have h2 : ⌊(z-d)/d⌋ = -1 := Int.floor_eq_iff.mpr (by
    norm_num
    constructor
    · rw [le_div_iff₀ hd];linarith [hz.1]
    rw [div_lt_iff₀ hd];linarith [hz.2])
  simp only [err,channel,base_eq hd,h1,h2,Int.cast_zero,Int.cast_neg,Int.cast_one,mul_zero,
    add_zero,add_sub_cancel_left,mul_neg_one]
  rw [show lattice d t x + (z-d) - (lattice d t x + -d) = z by ring]
  constructor <;>ring

theorem pair_cost (hd : 0 < d) (t x : ℝ) :
    let f := err (channel d t) (lattice d t x)
    (∫ z in Ico 0 d, f z ∂noise) + (∫ z in Ico (-d) 0, f z ∂noise) =
      ∫ z in Ioc 0 d, clash d z := by
  intro f
  let p := fun z => blend d z ^ 2*bell z
  let q := fun z => (d-blend d z)^2*bell (z-d)
  have hp : IntegrableOn p (Ico 0 d) := by
    have hh : Continuous p := ((blend_cont d).pow 2).mul (by unfold bell gaussianPDFReal;fun_prop)
    exact (hh.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hq : IntegrableOn q (Ico 0 d) := by
    have hh : Continuous q := ((continuous_const.sub (blend_cont d)).pow 2).mul
      (by unfold bell gaussianPDFReal;fun_prop)
    exact (hh.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have he := slide (fun z => f z*bell z) hd.le d
  rw [zero_sub,sub_self] at he
  rw [noisewt _ measurableSet_Ico,noisewt _ measurableSet_Ico,
    setIntegral_congr_set (Ico_ae_eq_Ioc (a := -d)),he,
    setIntegral_congr_set Ico_ae_eq_Ioc.symm,setIntegral_congr_set Ico_ae_eq_Ioc.symm]
  calc
    _ = (∫ z in Ico 0 d, p z) + ∫ z in Ico 0 d, q z := by
      congr 1
      · exact setIntegral_congr_fun measurableSet_Ico fun z hz =>
          congrArg (· * bell z) (pair_value hd t x hz).1
      exact setIntegral_congr_fun measurableSet_Ico fun z hz =>
        congrArg (· * bell (z-d)) (pair_value hd t x hz).2
    _ = _ := by
      rw [← integral_add hp hq]
      exact setIntegral_congr_fun measurableSet_Ico (fun z _ => blend_eq _ z)

end Wits.Gaussian.Stage

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionMills

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 3000000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}

theorem ramp (a b x : ℝ) :
    (∫ t in a..b, (t+x)^2) = ((b+x)^3-(a+x)^3)/3 := by
  have hd (t : ℝ) : HasDerivAt (fun y => (y+x)^3/3) ((t+x)^2) t := by
    convert (((hasDerivAt_id' t).add_const x).pow 3).div_const 3 using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => (y+x)^3/3)
    (fun t _ => hd t) (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

theorem one_period (x : ℝ) :
    (∫ t in (0:ℝ)..1, (1/2-Int.fract (x+t))^2) = 1/12 := by
  let a := Int.fract x
  let b := 1-a
  have ha : 0 ≤ a := Int.fract_nonneg x
  have ha' : a < 1 := Int.fract_lt_one x
  have hb : 0 ≤ b := sub_nonneg.mpr ha'.le
  have hb' : b ≤ 1 := sub_le_self _ ha
  have he (t : ℝ) : Int.fract (x+t) = Int.fract (a+t) := by
    rw [← Int.fract_sub_intCast (x+t) ⌊x⌋,show x+t-⌊x⌋ = a+t by unfold a Int.fract;ring]
  have hv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1/2-Int.fract t)^2 = (t-1/2)^2 := by
    intro t ht hu
    rcases eq_or_lt_of_le hu with h|h
    · subst t;norm_num
    rw [Int.fract_eq_self.mpr ⟨ht,h⟩]
    ring
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← Ioc_union_Ioc_eq_Ioc hb hb']
  have e₁ : EqOn (fun t => (1/2-Int.fract (x+t))^2)
      (fun t => (t+(a-1/2))^2) (Ioc 0 b) := by
    intro t ht
    dsimp only
    rw [he,hv _ (by linarith [ht.1]) (by unfold b at ht;linarith [ht.2])]
    ring
  have e₂ : EqOn (fun t => (1/2-Int.fract (x+t))^2)
      (fun t => (t+(a-3/2))^2) (Ioc b 1) := by
    intro t ht
    dsimp only
    rw [he,← Int.fract_sub_one,hv _ (by unfold b at ht;linarith [ht.1]) (by linarith [ht.2])]
    ring
  have hi (x l r : ℝ) : IntegrableOn (fun t => (t+x)^2) (Ioc l r) :=
    ((show Continuous (fun t : ℝ => (t+x)^2) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((hi _ _ _).congr_fun e₁.symm measurableSet_Ioc)
      ((hi _ _ _).congr_fun e₂.symm measurableSet_Ioc),
    setIntegral_congr_fun measurableSet_Ioc e₁,setIntegral_congr_fun measurableSet_Ioc e₂,
    ← intervalIntegral.integral_of_le hb,← intervalIntegral.integral_of_le hb',ramp,ramp]
  unfold b
  ring
end Wits.Gaussian.Wide

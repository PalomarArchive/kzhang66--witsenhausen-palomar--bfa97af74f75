/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Proposal

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

abbrev Statistic := (ℝ → ℝ) → ℝ
def coord (p : Parameters) (A : ℝ → ℝ) : Statistic := fun T => firstSq p T A
def mass (p : Parameters) (b : ℝ) : Statistic := fun T =>
  ∫ x, (Icc (-b) b).indicator (fun _ => (1:ℝ)) (T x) ∂p.source
def controlled (p : Parameters) (D : Statistic) (c : ℝ) :=
  0 ≤ c ∧ ∀ T, Signal p T → |D T| ≤ c+2*fittedCost p T/(p.k^2)
def values (p : Parameters) (D : Statistic) (t : ℝ) : Set ℝ :=
  {v | ∃ T h, Admissible p.source T h ∧ v = p.cost T h+t*D T}
def tilted (p : Parameters) (D : Statistic) (t : ℝ) := sInf (values p D t)
def radius (p : Parameters) := min 1 (p.k^2/4)
variable {D : Statistic} {t δ : ℝ}

theorem nonnegJ (p : Parameters) (T h : ℝ → ℝ) : 0 ≤ p.cost T h :=
  add_nonneg (mul_nonneg p.Kpos.le (integral_nonneg fun _ => sq_nonneg _))
    (integral_nonneg fun _ => sq_nonneg _)

theorem coord_control (ha : Signal p A) : controlled p (coord p A) (2*firstSq p id A) := by
  have hid : Signal p id := ⟨measurable_id,p.source_moment.1⟩
  refine ⟨mul_nonneg zero_le_two (integral_nonneg fun _ => sq_nonneg _),fun T ht => ?_⟩
  have h1 : p.k^2*(∫ x, (T x-x)^2 ∂p.source) ≤ fittedCost p T :=
    le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  have h2 := (le_div_iff₀ p.Kpos).mpr
    (show 2*(∫ x, (T x-x)^2 ∂p.source)*p.k^2 ≤ 2*fittedCost p T by linarith)
  have i1 := first_int hid ha
  have i2 := first_int ht hid
  unfold coord firstSq
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  apply le_trans _ (add_le_add le_rfl h2)
  rw [← integral_const_mul,← integral_const_mul]
  simp only [id_eq] at i1 i2 ⊢
  rw [← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  apply integral_mono (first_int ht ha) ((i1.const_mul 2).add (i2.const_mul 2))
  intro x
  simp only [Pi.add_apply,id_eq]
  linarith [sq_nonneg (T x+A x-2*x)]

theorem mass_control (p : Parameters) (b : ℝ) : controlled p (mass p b) 1 := by
  refine ⟨zero_le_one,fun T _ => ?_⟩
  have h : |mass p b T| ≤ ∫ _ : ℝ, (1:ℝ) ∂p.source := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const _)
    filter_upwards with x
    simp only [indicator]
    split <;> norm_num
  simp at h
  exact h.trans (le_add_of_nonneg_right (div_nonneg
    (mul_nonneg zero_le_two (nonnegJ p T _)) p.Kpos.le))

theorem tilt_coercive (hd : controlled p D c) (ht : |t| ≤ radius p)
    (hT : Admissible p.source T h) :
    p.cost T h/2 - c ≤ p.cost T h+t*D T := by
  have h1 := hd.2 _ (signal_sq hT)
  have hf : fittedCost p T ≤ p.cost T h := refit p.source_moment.1 hT _
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
  have ht1 := (le_min_iff.mp ht).1
  have ht2 := (le_min_iff.mp ht).2
  have h3 : |t| * (2*fittedCost p T/(p.k^2)) ≤ p.cost T h/2 := by
    apply le_trans (mul_le_mul_of_nonneg_right ht2
      (div_nonneg (mul_nonneg zero_le_two (nonnegJ p _ _)) p.Kpos.le))
    have hk := p.Kpos
    have hk2 := ne_of_gt hk
    calc
      _ = fittedCost p T / 2 := by
        have hpk : p.k ≠ 0 := by intro h; simp [h] at hk2
        unfold fittedCost
        field_simp [hpk] <;> ring
      _ ≤ _ := by linarith
  rw [mul_add,← abs_mul] at h2
  linarith only [h2,h3,neg_le_abs (t*D T),mul_le_of_le_one_left hd.1 ht1]

theorem tilt_test (hd : controlled p D c) (ht : |t| ≤ radius p)
    (hT : Admissible p.source T h) :
    tilted p D t ≤ p.cost T h+t*D T := by
  have hb : BddBelow (values p D t) := by
    refine ⟨-c,?_⟩
    rintro _ ⟨T,h,hT,rfl⟩
    exact le_trans (by linarith [nonnegJ p T h]) (tilt_coercive hd ht hT)
  exact csInf_le hb ⟨T,h,hT,rfl⟩

theorem eq_S26_1 (hd : controlled p D c) (ht : 0 < t) (hm : t ≤ radius p)
    (ha : Signal p A) (he : fittedCost p A ≤ p.optimum+δ) :
    (tilted p D t-p.optimum-δ)/t ≤ D A ∧ D A ≤ (p.optimum+δ-tilted p D (-t))/t := by
  have h1 := tilt_test hd (by rwa [abs_of_pos ht] : |t| ≤ radius p) (fit_ok ha)
  have h2 := tilt_test hd (by rwa [abs_neg,abs_of_pos ht] : |-t| ≤ radius p) (fit_ok ha)
  unfold fittedCost at he
  exact ⟨(div_le_iff₀ ht).mpr (by linarith),(le_div_iff₀ ht).mpr (by linarith)⟩

end Wits.Gaussian.V11

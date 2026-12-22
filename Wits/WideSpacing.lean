/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideSum

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {g : Set ℝ} {e : ℝ → ℝ} {c L ρ σ : ℝ} {i j : ℕ}
variable {δ β : ℝ}

def count (m : ℕ) := m+4
def blur (m : ℕ) := 4/(count m:ℝ)
def pitch (m : ℕ) := (4-1/(count m:ℝ))/(count m:ℝ)
def width (m : ℕ) := (4-2/(count m:ℝ))/(count m:ℝ)
theorem width_facts (m : ℕ) :
    0 < width m ∧ width m < pitch m ∧ pitch m ≤ blur m ∧ blur m ≤ 1 ∧
    (count m:ℝ)*pitch m < 4 ∧ (count m:ℝ)*width m = 4-2/(count m:ℝ) := by
  have hl : (4:ℝ) ≤ count m := by unfold count;push_cast;linarith
  have hp : (0:ℝ) < count m := by linarith
  unfold width pitch blur
  refine ⟨div_pos (sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))) hp,
    div_lt_div_of_pos_right (sub_lt_sub_left (div_lt_div_of_pos_right (by norm_num : (1:ℝ) < 2) hp) _) hp,
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hp.le,
    (div_le_iff₀ hp).mpr (by linarith),?_,mul_div_cancel₀ _ hp.ne'⟩
  rw [mul_div_cancel₀ _ hp.ne']
  exact sub_lt_self _ (by positivity)

theorem count_limit : Tendsto (fun m => (count m:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => show n ≤ count n from
    Nat.le_add_right _ _) tendsto_id)

theorem density_limit (hf : Test F B) :
    Tendsto (fun m => area F (blur m)/(4-2/(count m:ℝ))) atTop (𝓝 (area F 0/4)) := by
  have hh (m : ℕ) : |blur m| ≤ 1 := by
    rw [abs_of_pos (by unfold blur count; positivity)]
    exact (width_facts m).2.2.2.1
  have he := (tendsto_const_nhds (x := (4:ℝ))).sub (count_limit.const_div_atTop 2)
  rw [sub_zero] at he
  exact (area_limit hf hh (count_limit.const_div_atTop 4)).div he (by norm_num)

theorem shift_small (m : ℕ) (hβ : (count m:ℝ) ≤ β) :
    ∀ i < count m, |shiftBy β (pitch m) i| ≤ blur m := by
  obtain ⟨hw,hl,hb,_,_,_⟩ := width_facts m
  have hp := hw.trans hl
  have hc : (0:ℝ) < count m := by unfold count; positivity
  have h := hc.trans_le hβ
  intro i hi
  rw [shiftBy,abs_of_nonneg (by positivity)]
  apply le_trans _ hb
  rw [div_le_iff₀ h,mul_comm (pitch m)]
  exact mul_le_mul_of_nonneg_right ((show (i:ℝ) ≤ count m by exact_mod_cast hi.le).trans hβ) hp.le
end Wits.Gaussian.Wide

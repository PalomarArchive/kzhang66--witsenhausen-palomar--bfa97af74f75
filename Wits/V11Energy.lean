/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Growth
public import Wits.SearchStages

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

def LocalLimit (d : ℕ → ℝ → ℝ) (h : ℝ → ℝ) :=
  ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, |y| ≤ M → |d n y-h y| < ε

theorem loc_subseq {d : ℕ → ℝ → ℝ} (hd : LocalLimit d h) {k : ℕ → ℕ}
    (hk : StrictMono k) : LocalLimit (d ∘ k) h :=
  fun M ε hε => hk.tendsto_atTop.eventually (hd M ε hε)

theorem first_le (ha : Admissible p.source A g) (ht : Admissible p.source T h) :
    firstSq p A T ≤ p.mse A g T h := by
  obtain ⟨hi,he⟩ := source_lift (first_int (signal_sq ha) (signal_sq ht))
  unfold firstSq
  rw [← he]
  exact integral_mono hi (p.loss2_int ha ht) (fun w => le_add_of_nonneg_right (sq_nonneg _))

theorem first_follows {V d : ℕ → ℝ → ℝ} (ha : ∀ n, Admissible p.source (V n) (d n))
    (ht : Admissible p.source T h)
    (hm : Tendsto (fun n => p.mse (V n) (d n) T h) atTop (𝓝 0)) :
    Tendsto (fun n => firstSq p (V n) T) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => first_le (ha n) ht)

theorem energy_along {V d : ℕ → ℝ → ℝ} (ha : ∀ n, Admissible p.source (V n) (d n))
    (ht : Admissible p.source T h) (hb : ∀ n y, |d n y| ≤ 2*|y|+b)
    (hl : LocalLimit d h) (hh : Continuous h)
    (hv : Tendsto (fun n => firstSq p (V n) T) atTop (𝓝 0))
    (hw : ∀ᵐ w ∂p.source.prod noise, Tendsto (fun n => V n w.1) atTop (𝓝 (T w.1))) :
    Tendsto (fun n => p.cost (V n) (d n)) atTop (𝓝 (p.cost T h)) := by
  let f := fun n w => ‖p.energy (V n) (d n) w-p.energy T h w‖
  let C := 2*p.k^2+80
  let g := fun n (w : ℝ × ℝ) => C*(V n w.1-T w.1)^2
  let B := fun w => fixedPart p b T w+p.energy T h w
  have hm (n) : Measurable (f n) := by
    have a := (ha n).sig
    have a' := (ha n).recv
    have u := ht.sig
    have u' := ht.recv
    unfold f Parameters.energy squareErr
    fun_prop
  have hp : 0 ≤ C := by unfold C;positivity
  have h1 := p.energy_integral ht
  have h2 (n) := p.energy_integral (ha n)
  have h3 (n) := source_lift (first_int (signal_sq (ha n)) (signal_sq ht))
  have hb' : Integrable B (p.source.prod noise) := (fixed_int p (signal_sq ht) b).add h1.1
  have hg (n) : Integrable (g n) (p.source.prod noise) := (h3 n).1.const_mul C
  have hu (n) (w : ℝ × ℝ) : f n w ≤ B w+g n w := by
    have hd := energy_upper p (hb n) (V n) T w
    unfold f B g C
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [p.energy_nn (V n) (d n) w,p.energy_nn T h w]
  have he : Tendsto (fun n => ∫ w, f n w ∂p.source.prod noise) atTop (𝓝 0) := by
    refine vanishing_integral hm (fun _ _ => norm_nonneg _) hb'
      (fun w => add_nonneg (by unfold fixedPart;positivity) (p.energy_nn _ _ _)) hg
      (fun _ _ => mul_nonneg hp (sq_nonneg _)) hu ?_ ?_
    · filter_upwards [hw] with w hq
      have hd := Actions.receiver_at_moving_input hh (hq.add_const w.2) hl
      have h4 : Tendsto (fun n => p.energy (V n) (d n) w) atTop (𝓝 (p.energy T h w)) :=
        (((hq.sub_const w.1).pow 2).const_mul _).add ((hq.sub hd).pow 2)
      simpa only [sub_self,norm_zero] using (h4.sub_const (p.energy T h w)).norm
    · have h4 := hv.const_mul C
      rw [mul_zero] at h4
      apply h4.congr'
      filter_upwards with n
      unfold g
      rw [integral_const_mul,(h3 n).2]
      rfl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => norm_nonneg _)
  intro n
  change ‖p.cost (V n) (d n)-p.cost T h‖ ≤ _
  rw [← (h2 n).2,← h1.2,← integral_sub (h2 n).1 h1.1]
  exact norm_integral_le_integral_norm _

end Wits.Gaussian.V11

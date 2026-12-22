/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.JointLoss

@[expose] public section
open MeasureTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian.Parameters
open Search
set_option maxHeartbeats 360000
variable (p : Parameters)

theorem first_loss {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (h : Tendsto (fun n => a n+b n) atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ha
    (fun n => le_add_of_nonneg_right (hb n))

theorem exec_limit {u v a : ℕ → ℝ} {b : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hg : Tendsto (fun n => a n + (u n-v n)^2) atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 b)) : Tendsto u atTop (𝓝 b) := by
  have hd : Tendsto (fun n => (u n-v n)^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun _ => sq_nonneg _) (fun n => le_add_of_nonneg_left (ha n))
  have he : Tendsto (fun n => u n-v n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using hd.sqrt
  simpa only [sub_add_cancel,zero_add] using he.add hv

theorem receiver_move {s : ℕ → Bits} {r : Bits} (ht : Tendsto s atTop (𝓝 r))
    {x : ℕ → ℝ} {v : ℝ} (hx : Tendsto x atTop (𝓝 v)) (z : ℝ) :
    Tendsto (fun n => p.d (s n) (x n+z)) atTop (𝓝 (p.d r (v+z))) := by
  have h := (p.d_joint.tendsto (r,v+z)).comp (ht.prodMk_nhds (hx.add_const z))
  simpa only [Function.comp_apply] using! h

theorem near_pairs {s : ℕ → Bits} {r : Bits} (ht : Tendsto s atTop (𝓝 r))
    {S h : ℕ → ℝ → ℝ}
    (hg : ∀ᵐ w ∂p.source.prod noise,
      Tendsto (fun n => p.regret (s n) (S n) (h n) w) atTop (𝓝 0)) :
    (∀ᵐ x ∂p.source, Tendsto (fun n => S n x) atTop (𝓝 (p.T r x))) ∧
    ∀ᵐ w ∂p.source.prod noise,
      Tendsto (fun n => S n w.1) atTop (𝓝 (p.T r w.1)) ∧
      Tendsto (fun n => executed (S n) (h n) w) atTop (𝓝 (executed (p.T r) (p.d r) w)) := by
  have hrow : ∀ᵐ x ∂p.source, Tendsto (fun n => p.gap (s n) x (S n x)) atTop (𝓝 0) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hg] with x hx
    obtain ⟨z,hz⟩ := hx.exists
    exact first_loss (a := fun n => p.gap (s n) x (S n x))
      (b := fun n => diffSq (S n) (h n) (p.d (s n)) (x,z))
      (fun n => p.gap_nonneg _ _ _) (fun _ => sq_nonneg _) hz
  have hs := p.near_actions (S := S) ht hrow
  have hs' : ∀ᵐ w ∂p.source.prod noise, Tendsto (fun n => S n w.1) atTop (𝓝 (p.T r w.1)) :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs
  refine ⟨hs,?_⟩
  filter_upwards [hg,hs'] with w hw hx
  refine ⟨hx,?_⟩
  exact exec_limit (u := fun n => executed (S n) (h n) w)
    (v := fun n => executed (S n) (p.d (s n)) w)
    (a := fun n => p.gap (s n) w.1 (S n w.1)) (fun n => p.gap_nonneg _ _ _) hw
    (p.receiver_move ht hx w.2)

theorem energy_limit {S h : ℕ → ℝ → ℝ} {T d : ℝ → ℝ}
    (ha : ∀ n, Admissible p.source (S n) (h n)) (ho : Admissible p.source T d)
    (hc : Tendsto (fun n => p.cost (S n) (h n)) atTop (𝓝 (p.cost T d)))
    (hw : ∀ᵐ w ∂p.source.prod noise,
      Tendsto (fun n => S n w.1) atTop (𝓝 (T w.1)) ∧
      Tendsto (fun n => executed (S n) (h n) w) atTop (𝓝 (executed T d w))) :
    Tendsto (fun n => p.mse (S n) (h n) T d) atTop (𝓝 0) := by
  let C := 6/p.k^2+4
  have hp : 0 ≤ C := by have := p.Kpos; unfold C; positivity
  let b := fun w => C*(p.energy T d w+p.energy T d w)
  let g := fun n w => C*(p.energy (S n) (h n) w+p.energy T d w)
  let f := fun n (w : ℝ × ℝ) => (S n w.1-T w.1)^2 + (executed (S n) (h n) w-executed T d w)^2
  have h₁ := p.energy_integral ho
  have h₂ (n) := p.energy_integral (ha n)
  have hb : Integrable b (p.source.prod noise) := (h₁.1.add h₁.1).const_mul C
  have hg (n) : Integrable (g n) (p.source.prod noise) := ((h₂ n).1.add h₁.1).const_mul C
  have hf (n) : Measurable (f n) := by
    have hS := (ha n).sig
    have hh := (ha n).recv
    have hT := ho.sig
    have hd := ho.recv
    unfold f executed
    fun_prop
  refine moving_majorant (f := f) (g := g) (b := b) (μ := p.source.prod noise) hf (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hb
    (fun w => mul_nonneg hp (add_nonneg (p.energy_nn _ _ _) (p.energy_nn _ _ _))) hg
    (fun _ w => mul_nonneg hp (add_nonneg (p.energy_nn _ _ _) (p.energy_nn _ _ _)))
    (fun n w => p.energy_comparison (S n) (h n) T d w) ?_ ?_ ?_
  · filter_upwards [hw] with w h
    simpa only [f,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
      using (((h.1.sub_const (T w.1)).pow 2).add ((h.2.sub_const (executed T d w)).pow 2))
  · filter_upwards [hw] with w h
    exact (((((h.1.sub_const w.1).pow 2).const_mul (p.k^2)).add
      ((h.1.sub h.2).pow 2)).add_const (p.energy T d w)).const_mul C
  · unfold g b
    rw [integral_const_mul,integral_add h₁.1 h₁.1,h₁.2]
    apply ((hc.add_const (p.cost T d)).const_mul C).congr'
    filter_upwards with n
    rw [integral_const_mul,integral_add (h₂ n).1 h₁.1,(h₂ n).2,h₁.2]
end Wits.Gaussian.Parameters

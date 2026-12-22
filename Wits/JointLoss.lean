/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SmallLoss

@[expose] public section
/- Recover uniform integrability from convergence of the actual nonnegative
   cost and its mean, without a common pointwise bound on near minimizers. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian
open Search
set_option maxHeartbeats 900000

theorem moving_majorant {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} {b : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hn : ∀ n x, 0 ≤ f n x)
    (hb : Integrable b μ) (hp : ∀ x, 0 ≤ b x)
    (hg : ∀ n, Integrable (g n) μ) (hgn : ∀ n x, 0 ≤ g n x)
    (hu : ∀ n x, f n x ≤ g n x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0))
    (hs : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (b x)))
    (hl : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, b x ∂μ))) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0) := by
  let m := fun n x => min (g n x) (b x)
  have hm (n) : AEStronglyMeasurable (m n) μ :=
    ((hg n).aemeasurable.min hb.aemeasurable).aestronglyMeasurable
  have hle (n x) : ‖m n x‖ ≤ b x := by
    simp only [m,Real.norm_eq_abs,abs_of_nonneg (le_min (hgn n x) (hp x)),min_le_right]
  have hi (n) := hb.mono' (hm n) (.of_forall (hle n))
  have hc : Tendsto (fun n => ∫ x, m n x ∂μ) atTop (𝓝 (∫ x, b x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence b hm hb
      (fun n => .of_forall (hle n)) ?_
    filter_upwards [hs] with x hx
    simpa only [min_self] using hx.min (tendsto_const_nhds (x := b x))
  refine vanishing_integral hf hn hb hp (g := fun n x => g n x-m n x)
    (fun n => (hg n).sub (hi n)) (fun n x => sub_nonneg.mpr (min_le_left _ _))
    (fun n x => by change f n x ≤ b x + (g n x-min (g n x) (b x));linarith [hu n x,min_le_right (g n x) (b x)]) ht ?_
  have h := hl.sub hc
  rw [sub_self] at h
  apply h.congr'
  exact .of_forall fun n => (integral_sub (hg n) (hi n)).symm

namespace Parameters
variable (p : Parameters)

def regret (s : Bits) (S h : ℝ → ℝ) (w : ℝ × ℝ) :=
  p.gap s w.1 (S w.1) + diffSq S h (p.d s) w

theorem regret_nn (s : Bits) (S h : ℝ → ℝ) (w : ℝ × ℝ) : 0 ≤ p.regret s S h w :=
  add_nonneg (p.gap_nonneg _ _ _) (sq_nonneg _)

theorem regret_integral {s : Bits} {S h : ℝ → ℝ} (ha : Admissible p.source S h)
    (hs : p.d s = post (p.source.map S)) :
    Integrable (p.regret s S h) (p.source.prod noise) ∧
    (∫ w, p.regret s S h w ∂p.source.prod noise) = p.cost S h-p.cost (p.T s) (p.d s) := by
  obtain ⟨hi,he,_⟩ := p.row_loss ha hs
  have hh : Admissible p.source S (p.d s) := hs.symm ▸ fitted_admissible p.source_moment.1 ha
  have hv := diffSq_int ha hh
  have hm : Integrable (fun x => p.gap s x (S x)) ((p.source.prod noise).map Prod.fst) := by
    simpa using hi
  have hq : Integrable (fun w => p.gap s w.1 (S w.1)) (p.source.prod noise) :=
    hm.comp_measurable measurable_fst
  have ht : (∫ w, p.gap s w.1 (S w.1) ∂p.source.prod noise) = p.cost S (p.d s)-p.cost (p.T s) (p.d s) := by
    rw [integral_prod _ hq]
    simpa using he
  have hr : (∫ w, diffSq S h (p.d s) w ∂p.source.prod noise) =
       p.cost S h-p.cost S (p.d s) := by rw [hs];exact shared_projection p.source_moment.1 ha _
  refine ⟨hq.add hv,?_⟩
  unfold regret
  rw [integral_add hq hv,ht,hr]
  ring

def energy (S h : ℝ → ℝ) (w : ℝ × ℝ) := p.k^2*(S w.1-w.1)^2+squareErr S h w

theorem energy_nn (S h : ℝ → ℝ) (w : ℝ × ℝ) : 0 ≤ p.energy S h w :=
  add_nonneg (mul_nonneg p.Kpos.le (sq_nonneg _)) (sq_nonneg _)

theorem energy_integral {S h : ℝ → ℝ} (ha : Admissible p.source S h) :
    Integrable (p.energy S h) (p.source.prod noise) ∧
    (∫ w, p.energy S h w ∂p.source.prod noise) = p.cost S h := by
  have hm : Integrable (fun x => (S x-x)^2) ((p.source.prod noise).map Prod.fst) := by
    simpa using ha.effort
  have hi : Integrable (fun w => p.k^2*(S w.1-w.1)^2) (p.source.prod noise) :=
    (hm.comp_measurable measurable_fst).const_mul _
  refine ⟨hi.add ha.est,?_⟩
  unfold energy cost J
  rw [integral_add hi ha.est,integral_prod _ hi]
  simp [integral_const_mul]

theorem energy_comparison (S h T d : ℝ → ℝ) (w : ℝ × ℝ) :
    (S w.1-T w.1)^2 + (executed S h w-executed T d w)^2 ≤
      (6/p.k^2+4)*(p.energy S h w+p.energy T d w) := by
  let a := S w.1
  let b := T w.1
  let c := executed S h w
  let e := executed T d w
  let x := w.1
  let K := p.k^2
  let A := (a-x)^2+(b-x)^2
  let B := (a-c)^2+(b-e)^2
  have h : (a-b)^2+(c-e)^2 ≤ 6*A+4*B := by
    unfold A B
    linarith [sq_nonneg (a+b-2*x),sq_nonneg (c-e-2*(a-b)),sq_nonneg (a-c+b-e)]
  refine h.trans ?_
  change 6*A+4*B ≤ (6/K+4)*(K*(a-x)^2+(a-c)^2+(K*(b-x)^2+(b-e)^2))
  rw [show K*(a-x)^2+(a-c)^2+(K*(b-x)^2+(b-e)^2) = K*A+B by unfold A B;ring]
  have hp : 0 < K := p.Kpos
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have ht : 6/K*(K*A) = 6*A := by field_simp <;> ring
  rw [add_mul (6/K) 4,mul_add (6/K) (K*A),ht,mul_add (4:ℝ) (K*A)]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
end Parameters
end Wits.Gaussian

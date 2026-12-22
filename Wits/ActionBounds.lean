/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharedObservation

@[expose] public section
/- S14. RMS estimates of actual random variables on their corresponding
   probability spaces. Each estimate used for a piece is exposed below. -/
open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.Reference
set_option maxHeartbeats 1150000

def rms {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :=
  Real.sqrt (∫ x, (f x)^2 ∂μ)
structure Bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (c : ℝ) : Prop where
  meas : Measurable f
  int : Integrable (fun x => (f x)^2) μ
  sq : (∫ x, (f x)^2 ∂μ) ≤ c^2

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} {a b : ℝ}
theorem Bound.weaken (hf : Bound μ f a) (ha : 0 ≤ a) (hle : a ≤ b) :
    Bound μ f b := ⟨hf.meas,hf.int,hf.sq.trans (pow_le_pow_left₀ ha hle 2)⟩

theorem Bound.rms_le (hf : Bound μ f a) (ha : 0 ≤ a) : rms μ f ≤ a :=
  Real.sqrt_le_iff.mpr ⟨ha,hf.sq⟩

theorem Bound.add (hf : Bound μ f a) (hg : Bound μ g b) (ha : 0 < a) (hb : 0 < b) :
    Bound μ (fun x => f x+g x) (a+b) := by
  have hint : Integrable (fun x => (f x+g x)^2) μ := by
    apply ((hf.int.add hg.int).const_mul (2:ℝ)).mono'
      ((hf.meas.add hg.meas).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    linarith [sq_nonneg (f x-g x)]
  refine ⟨hf.meas.add hg.meas,hint,?_⟩
  have hm := integral_mono (hint.const_mul (a*b))
    ((hf.int.const_mul ((a+b)*b)).add (hg.int.const_mul ((a+b)*a)))
    (fun x => by simp only [Pi.add_apply]; linarith [sq_nonneg (b*f x-a*g x)])
  simp only [Pi.add_apply,integral_add (hf.int.const_mul ((a+b)*b)) (hg.int.const_mul ((a+b)*a)),
    integral_const_mul] at hm
  apply le_of_mul_le_mul_left _ (show 0 < a*b by positivity)
  linarith [mul_le_mul_of_nonneg_left hf.sq (show 0 ≤ (a+b)*b by positivity),
    mul_le_mul_of_nonneg_left hg.sq (show 0 ≤ (a+b)*a by positivity)]

theorem aligned_base {R p Q : ℝ} (hr : R ≤ 2.79e-12) (hp : p ≤ 1.02e-9)
    (hq : Q ≤ 1e-12) :
    4*R+3e-13+1.42*p+7e-8*Real.sqrt (2*Q) < 1.47e-9 := by
  have h : Real.sqrt (2*Q) ≤ 2e-6 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  linarith

theorem aligned_delta {M : ℝ} (hm : M ≤ 2.01e-27) :
    Real.sqrt 2.001*1.47e-9+0.04*Real.sqrt M ≤ 2.1e-9 := by
  have h₁ : Real.sqrt 2.001 ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h₂ : Real.sqrt M ≤ 4.5e-14 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  linarith

theorem projected_budget {M : ℝ} (hm : M ≤ 1.63e-19) :
    4000*(2.1e-9:ℝ)^2+0.8*M+6e-19 < (1.34e-7)^2 := by linarith

theorem strip_root {M : ℝ} (hm : M ≤ 1.57e-10) : Real.sqrt M ≤ 1.254e-5 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩

theorem tail_energy {p m E : ℝ} (hp : p ≤ 6e-23) (hm : m ≤ 1.6e-19)
    (he : E ≤ 4*m+5000*p) : E < (1e-9)^2 := by linarith

theorem rms_estimator_movement {m₁ m₂ m₃ m₄ : ℝ} (h₁ : m₁ ≤ 1) (h₂ : m₂ ≤ 1)
    (h₃ : m₃ ≤ 2) (h₄ : m₄ ≤ 3) :
    2166^2+2*2166*92*m₁+(92^2+2*2166)*m₂+184*m₃+m₄ < 2400^2 := by linarith

def law := classical.source.prod noise
def obsDiff (h : ℝ → ℝ) (w : ℝ × ℝ) :=
  executed I94 h w-executed I94 (recv classical) w
theorem same_bound {h : ℝ → ℝ} (ha : Admissible classical.source I94 h)
    {M : ℝ} (hm : M ≤ 1.63e-19)
    (hc : classical.cost I94 h-classical.optimum ≤ 4000*(2.1e-9)^2+0.8*M+6e-19) :
    Bound law (obsDiff h) 1.34e-7 ∧ rms law (obsDiff h) < 1.34e-7 := by
  have hh := ha.recv
  have hi := ha.sig
  have hd := (reference_feasible classical).recv
  have hs : (∫ w, (obsDiff h w)^2 ∂law) = classical.cost I94 h-benchmark :=
    shared_projection classical.source_moment.1 ha _
  have hu : (∫ w, (obsDiff h w)^2 ∂law) < (1.34e-7)^2 := by
    linarith [projected_budget hm,eq_6_4_left]
  refine ⟨⟨by unfold obsDiff executed; fun_prop,
    diffSq_int ha (reference_feasible classical),hu.le⟩,?_⟩
  exact Real.sqrt_lt' (by norm_num) |>.mpr hu

def firstError (T : ℝ → ℝ) (x : ℝ) := I94 x-T x
def secondError (T h : ℝ → ℝ) (w : ℝ × ℝ) :=
  executed T h w-executed I94 (recv classical) w

/-- Inputs for the S14 split. U and H account for aligned errors,
    the exceptional intervals and the omitted tails, in that order. -/
structure Pieces (T h : ℝ → ℝ) (M₀ M₁ M₂ : ℝ) (U : Fin 3 → ℝ → ℝ)
    (H : Fin 3 → ℝ × ℝ → ℝ) : Prop where
  adm : Admissible classical.source I94 h
  m₀ : M₀ ≤ 1.57e-10
  m₁ : M₁ ≤ 1.63e-19
  m₂ : M₂ ≤ 2.01e-27
  compare : classical.cost I94 h-classical.optimum ≤ 4000*(2.1e-9)^2+0.8*M₁+6e-19
  signal : firstError T = fun x => U 0 x+U 1 x+U 2 x
  receiver : secondError T h = fun w => obsDiff h w+H 0 w+H 1 w+H 2 w
  alignU : Bound classical.source (U 0) (Real.sqrt 2.001*1.47e-9+0.04*Real.sqrt M₂)
  stripU : Bound classical.source (U 1) (10*Real.sqrt M₀)
  tailU : Bound classical.source (U 2) 2e-9
  alignH : Bound law (H 0) (2400*2.1e-9)
  stripH : Bound law (H 1) (13*Real.sqrt M₀)
  tailH : Bound law (H 2) 3e-9

theorem theorem_6_2_actions {T h : ℝ → ℝ} {M₀ M₁ M₂ U H}
    (hp : Pieces T h M₀ M₁ M₂ U H) :
    rms classical.source (firstError T) < 1.3e-4 ∧
    rms law (secondError T h) < 1.7e-4 ∧ rms law (obsDiff h) < 1.34e-7 := by
  have hs := strip_root hp.m₀
  have ha := hp.alignU.weaken (by positivity) (aligned_delta hp.m₂)
  have hu := hp.stripU.weaken (by positivity) (show 10*Real.sqrt M₀ ≤ 10*1.254e-5 by linarith)
  have hh := hp.stripH.weaken (by positivity) (show 13*Real.sqrt M₀ ≤ 13*1.254e-5 by linarith)
  obtain ⟨h1,h2⟩ := same_bound hp.adm hp.m₁ hp.compare
  rw [hp.signal,hp.receiver]
  have h3 := (ha.add hu (by norm_num) (by norm_num)).add hp.tailU (by norm_num) (by norm_num)
  have h4 := ((h1.add hp.alignH (by norm_num) (by norm_num)).add hh
    (by norm_num) (by norm_num)).add hp.tailH (by norm_num) (by norm_num)
  exact ⟨(h3.rms_le (by norm_num)).trans_lt (by norm_num),
    (h4.rms_le (by norm_num)).trans_lt (by norm_num),h2⟩
end Wits.Gaussian.Reference

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11DualLimits
public import Wits.CanonicalPoints

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

/-- Finite decision trees on rational cuts. Both choices of endpoint are allowed. -/
inductive RatStep : (ℝ → ℝ) → Prop
  | base (q : ℚ) : RatStep (fun _ => (q:ℝ))
  | lt (q : ℚ) {A B} : RatStep A → RatStep B →
      RatStep (fun x => if x < (q:ℝ) then A x else B x)
  | le (q : ℚ) {A B} : RatStep A → RatStep B →
      RatStep (fun x => if x ≤ (q:ℝ) then A x else B x)

theorem signal_cut {P : ℝ → Prop} [DecidablePred P] (hs : MeasurableSet {x | P x})
    (ha : Signal p A) (hb : Signal p B) : Signal p (fun x => if P x then A x else B x) := by
  refine ⟨Measurable.ite hs ha.1 hb.1,?_⟩
  have he : (fun x => (if P x then A x else B x)^2) =
      {x | P x}.piecewise (fun x => (A x)^2) (fun x => (B x)^2) := by
    funext x
    simp only [Set.piecewise,mem_setOf_eq]
    split <;> rfl
  rw [he]
  exact Integrable.piecewise hs.nullMeasurableSet ha.2.integrableOn hb.2.integrableOn

theorem RatStep.signal (p : Parameters) (ha : RatStep A) : Signal p A := by
  induction ha with
  | base q => exact ⟨measurable_const,integrable_const _⟩
  | lt q _ _ h1 h2 => exact signal_cut measurableSet_Iio h1 h2
  | le q _ _ h1 h2 => exact signal_cut measurableSet_Iic h1 h2

theorem zero_test : RatStep (fun _ => 0) := by simpa using RatStep.base 0

def probe (q r : ℚ) : ℝ → ℝ :=
  fun x => if x ≤ (q:ℝ) then 0 else if x < (r:ℝ) then 1 else 0

theorem probe_step (q r : ℚ) : RatStep (probe q r) := by
  exact RatStep.le q zero_test (RatStep.lt r (by simpa using RatStep.base 1) zero_test)

theorem probe_eval (q r : ℚ) (x : ℝ) :
    probe q r x = if x ∈ Ioo (q:ℝ) (r:ℝ) then 1 else 0 := by
  unfold probe
  simp only [mem_Ioo]
  by_cases hl : x ≤ (q:ℝ)
  · simp [hl,not_lt.mpr hl]
  · simp [hl,lt_of_not_ge hl]

theorem separated (ht : T ∈ p.canonical) (hu : U ∈ p.canonical) (hl : T x < U x) :
    ∃ q r : ℚ, (q:ℝ) < r ∧ ∀ y ∈ Ioo (q:ℝ) (r:ℝ), T y < U y := by
  obtain ⟨m,htm,hmu⟩ := exists_between hl
  have he : ∀ᶠ y in 𝓝[>] x, T y < U y := by
    filter_upwards [(ht.2.2 x).eventually_lt_const htm,(hu.2.2 x).eventually_const_le hmu]
      with y ht' hu'
    exact ht'.trans_le hu'
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < b from hb)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hq'
  exact ⟨q,r,hr,fun _ hy => hsub ⟨hq.trans hy.1,hy.2.trans hr'⟩⟩

end Wits.Gaussian.V11

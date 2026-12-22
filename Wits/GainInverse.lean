/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainFloor
public import Wits.Ramp

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
open Ramp Trace
variable {p : Parameters} {T : ℝ → ℝ} {L : ℝ}

theorem target (ht : T ∈ p.canonical) : Target T p.σ :=
  ⟨(p.lemma_2_2 ht.1 ht.2.1 ht.2.2).2.2.2.1,(Remote.canonical_policy ht).sig,ht.2.2⟩

theorem ends (ht : T ∈ p.canonical) :
    Tendsto T atTop atTop ∧ Tendsto T atBot atBot := chosen_unbounded p.Kpos (Remote.canonical_policy ht).opt

theorem ramp_cont (ht : T ∈ p.canonical) (hl : 2 < L) : Continuous (S T L) := by
  have hp : LipschitzWith (Real.toNNReal L) (S T L) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (by linarith)]
    exact (target ht).lipschitz hl y x
  exact hp.continuous

theorem ramp_ends (ht : T ∈ p.canonical) (hl : 2 < L) :
    Tendsto (S T L) atTop atTop ∧ Tendsto (S T L) atBot atBot := by
  have h := target ht
  refine ⟨tendsto_atTop_mono (h.base hl) (ends ht).1,?_⟩
  apply tendsto_atBot.mpr
  intro b
  obtain ⟨y,hy⟩ := ((ends ht).2.eventually (eventually_le_atBot b)).exists
  have hp : 0 < L := by linarith
  filter_upwards [eventually_le_atBot y,eventually_le_atBot (y+(b-(2*|y|+2*p.σ))/L)] with x hx hx'
  apply Target.upper
  intro z hz
  rcases le_total z y with hyz|hyz
  · exact (sub_le_self _ (mul_nonneg hp.le (sub_nonneg.mpr hz))).trans ((h.inc.monotone hyz).trans hy)
  have h1 := (le_div_iff₀ hp).mp (show x-y ≤ (b-(2*|y|+2*p.σ))/L by linarith)
  linarith only [h1,h.major hyz,mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hyz)]

def inv (T : ℝ → ℝ) (L : ℝ) := Function.invFun (S T L)
def cut (T : ℝ → ℝ) (v : ℝ) := sInf {x | v ≤ T x}

theorem left_inv (ht : T ∈ p.canonical) (hl : 2 < L) (x : ℝ) : inv T L (S T L x) = x :=
  Function.leftInverse_invFun ((target ht).strict hl).injective x

theorem right_inv (ht : T ∈ p.canonical) (hl : 2 < L) (v : ℝ) : S T L (inv T L v) = v :=
  Function.rightInverse_invFun ((ramp_cont ht hl).surjective
    (ramp_ends ht hl).1 (ramp_ends ht hl).2) v

theorem inv_strict (ht : T ∈ p.canonical) (hl : 2 < L) : StrictMono (inv T L) := by
  intro x y hxy
  apply ((target ht).strict hl).lt_iff_lt.mp
  rwa [right_inv ht hl,right_inv ht hl]

theorem cut_le (ht : T ∈ p.canonical) (v x : ℝ) : cut T v ≤ x ↔ v ≤ T x := by
  let A := {x | v ≤ T x}
  have hn : A.Nonempty := ((ends ht).1.eventually (eventually_ge_atTop v)).exists
  obtain ⟨z,hz⟩ := ((ends ht).2.eventually (eventually_lt_atBot v)).exists
  have hm := (target ht).inc.monotone
  have hb : BddBelow A := ⟨z, fun _ hw => le_of_not_gt fun h =>
    not_le.mpr ((hm h.le).trans_lt hz) hw⟩
  refine ⟨fun hx => ?_,fun hv => csInf_le hb hv⟩
  apply ge_of_tendsto (ht.2.2 x)
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨a,ha,hay⟩ := exists_lt_of_csInf_lt hn (hx.trans_lt (show x < y from hy))
  exact le_trans ha (hm hay.le)

theorem cut_mono (ht : T ∈ p.canonical) : Monotone (cut T) := by
  intro x y hxy
  exact (cut_le ht _ _).mpr (hxy.trans ((cut_le ht y _).mp le_rfl))

theorem inv_limit (ht : T ∈ p.canonical) (v : ℝ) :
    Tendsto (fun L => inv T L v) atTop (𝓝 (cut T v)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have he : T a < v := lt_of_not_ge (fun hv => not_le.mpr ha ((cut_le ht v a).mpr hv))
    filter_upwards [eventually_gt_atTop (2:ℝ),((target ht).limiting a).eventually_lt_const he] with L hl hs
    apply ((target ht).strict hl).lt_iff_lt.mp
    rwa [right_inv ht hl]
  intro b hb
  filter_upwards [eventually_gt_atTop (2:ℝ)] with L hl
  refine lt_of_le_of_lt (((target ht).strict hl).le_iff_le.mp ?_) hb
  rw [right_inv ht hl]
  exact ((cut_le ht v _).mp le_rfl).trans ((target ht).base hl _)

end Wits.Gaussian.Gain

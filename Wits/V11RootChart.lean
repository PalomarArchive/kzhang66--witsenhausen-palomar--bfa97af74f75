/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Root

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

variable {D : ℕ → ℝ → ℝ} {k : ℕ → ℕ} {u : ℕ → ℝ}

theorem Rows.first_state (s : Rows K D Q) (hk : Tendsto k atTop atTop)
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => deriv (inverseState K (D (k n))) (u n)) atTop
      (𝓝 (deriv (inverseState K Q) x)) := by
  simp_rw [fun n => state_first (s.analytic (k n)) K (u n),state_first s.final]
  exact ((s.second hk hu).const_mul _).const_add _

theorem Rows.second_state (s : Rows K D Q) (hk : Tendsto k atTop atTop)
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => deriv (deriv (inverseState K (D (k n)))) (u n)) atTop
      (𝓝 (deriv (deriv (inverseState K Q)) x)) := by
  simp_rw [fun n => state_second (s.analytic (k n)) K (u n),state_second s.final]
  exact (s.third hk hu).const_mul _

def injective_chart (K : ℝ) (Q : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, deriv (inverseState K Q) t ≠ 0) ∧
  ∀ x v w, v ∈ I → w ∈ I → Opt K Q x v → Opt K Q x w → v = w

theorem chart_injective (hk : 0 < K) (ha : ∀ v, AnalyticAt ℝ Q v)
    (hc : OrdConnected I) (he : ∀ t ∈ I, deriv (inverseState K Q) t ≠ 0) :
    injective_chart K Q I := by
  have h0 : Continuous (inverseState K Q) :=
    continuous_iff_continuousAt.mpr fun v => (analytic_state K ha v).continuousAt
  refine ⟨he,?_⟩
  have h1 {x v w : ℝ} (hv : v ∈ I) (hw : w ∈ I)
      (h : Opt K Q x v) (h' : Opt K Q x w) (hlt : v < w) : False := by
    obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_zero hlt h0.continuousOn
      ((inverse_state hk ha h).trans (inverse_state hk ha h').symm)
    exact he z (hc.out hv hw (Ioo_subset_Icc_self hz)) hz'
  intro x v w hv hw h h'
  exact le_antisymm (le_of_not_gt (h1 hw hv h' h)) (le_of_not_gt (h1 hv hw h h'))

theorem Rows.chart (s : Rows K D Q) (hd : deriv (inverseState K Q) x ≠ 0)
    (hm : 0 < y) :
    ∃ e > 0, e < y ∧ ∀ᶠ n in atTop,
      injective_chart K (D n) (Ioo (x-e) (x+e)) := by
  have hh : Tendsto (fun z : ℕ × ℝ => deriv (inverseState K (D z.1)) z.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (deriv (inverseState K Q) x)) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro f hf
    exact s.first_state (tendsto_fst.comp hf) (tendsto_snd.comp hf)
  obtain ⟨P,hP,U,hU,h⟩ := eventually_prod_iff.mp (hh.eventually (isOpen_ne.mem_nhds hd))
  obtain ⟨r,hr,hsub⟩ := Metric.eventually_nhds_iff.mp hU
  refine ⟨min r (y/2),by positivity,lt_of_le_of_lt (min_le_right _ _) (by linarith),?_⟩
  filter_upwards [hP] with n hn
  apply chart_injective s.pos (s.analytic n) ordConnected_Ioo
  intro t ht
  apply h hn
  apply hsub
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [ht.1,ht.2,min_le_left r (y/2)]

end Wits.Gaussian.V11

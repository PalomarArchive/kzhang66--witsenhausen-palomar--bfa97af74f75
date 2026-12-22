/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GridCost

@[expose] public section
/- Actual rational staircase witnesses and a common choice of stages for
   all streams. Resolution is chosen by compactness, not an algorithm.
   The use of a sample of F is deliberately exposed in grid_stage_exists. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters
open Grid Search
set_option maxHeartbeats 1400000

def tau (q : ℕ) := η q / 100
theorem tau_pos (q : ℕ) : 0 < tau q := div_pos (eta_pos q) (by norm_num)
theorem tau_zero : Tendsto tau atTop (𝓝 0) := by
  unfold tau
  simpa [tau,Function.comp_def] using eta_lim.div_const 100
theorem high_stage (M : ℝ) : ∀ᶠ q : ℕ in atTop, M ≤ (q:ℝ)+1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop M)] with q hq
  exact hq.trans (by linarith)

variable (p : Parameters)
structure GridGood (q n : ℕ) : Prop where
  above : q < n
  score : ∀ r, |(down n (p.F (cut n r)):ℝ) - p.F r| < tau q
  cost : ∀ r, p.cost (p.gridA n r) (p.gridB n r) < p.F r + tau q
  row : ∀ r x, |x| ≤ (q:ℝ)+1 → p.missed n x → |p.gap r x (p.gridA n r x)| < tau q
  recv : ∀ r x, |x| ≤ (q:ℝ)+1 → |p.gridB n r x - p.d r x| < tau q
  tests : ∀ j ≤ q, ∀ r, |p.gridA n r (p.x j)-p.family.tests.V r j| < tau q
  error : ∀ r, p.mse (p.gridA n r) (p.gridB n r) (p.T r) (p.d r) < ((1/2:ℝ)^(q+1))^2

theorem eventual_grid (hp : p.rationalStates) (hi : Function.Injective p.x) (q : ℕ) :
    ∀ᶠ n in atTop, p.GridGood q n := by
  have hr : ∀ᶠ n in atTop, ∀ j ∈ Iic q, ∀ s,
      |p.gridA n s (p.x j)-p.family.tests.V s j| < tau q :=
    (eventually_all_finite (finite_Iic q)).mpr fun j _ => p.grid_prescribed hi j (tau_pos q)
  filter_upwards [eventually_gt_atTop q,p.grid_score (tau_pos q),p.grid_cost hp (tau_pos q),
    p.grid_gap (q+1) (tau_pos q),p.grid_other (q+1) (tau_pos q),hr,
    p.grid_mse hp (show 0 < ((1/2:ℝ)^(q+1))^2 by positivity)]
    with n hn hf hc hg hd hs hm
  exact ⟨hn,hf,hc,hg,hd,hs,hm⟩

/-- The output format used below. All bounds are simultaneous in r.
    S and h receive the zero-extended prefix, as in the selection rule. -/
structure StageTables where
  e : Data
  S : Tables
  h : Tables
  N : ℕ → ℕ
  increasing : StrictMono N
  positive : ∀ q, 0 < N q
  width : ∀ q, e.width q = 2*(N q)^2
  obj : e.F = p.F
  rational : ∀ q r, ∃ v : ℚ, e.score q r = v
  finite : ∀ q r, RationalStep (S q r) ∧ RationalStep (h q r)
  adm : ∀ q r, Admissible p.source (via e S q r) (via e h q r)
  signal : ∀ q r x, |S q r x| ≤ 2*|x|+p.tableBound
  recv : ∀ q r y, |h q r y| ≤ 2*|y|+p.tableBound
  cost : ∀ q r, p.cost (via e S q r) (via e h q r) ≤ e.scoreAt q r + η q/2
  row : ∀ (q : ℕ) r x, |x| ≤ (q:ℝ)+1 → p.missed (N q) x → |p.gap r x (via e S q r x)| ≤ 9*tau q
  localH : ∀ (q : ℕ) r y, |y| ≤ (q:ℝ)+1 → |via e h q r y - p.d r y| ≤ tau q
  prescribed : ∀ q j, j ≤ q → ∀ r, |via e S q r (p.x j)-p.family.tests.V r j| ≤ tau q
  error : ∀ q r, p.mse (via e S q r) (via e h q r) (p.T r) (p.d r) < ((1/2:ℝ)^(q+1))^2

theorem grid_stage_exists (hp : p.rationalStates) (hi : Function.Injective p.x) :
    Nonempty p.StageTables := by
  have hh (q : ℕ) := eventually_atTop.1 (p.eventual_grid hp hi q)
  choose k hk using hh
  let N := growing k
  obtain ⟨hm,hu⟩ := growing_properties k
  have hg (q) : p.GridGood q (N q) := hk q _ (hu q).le
  have err (q : ℕ) (s : Bits) : |(down (N q) (p.F (cut (N q) s)):ℝ) - p.F s| ≤ η q/2 := by
    have ha := (hg q).score s
    unfold tau at ha
    linarith [eta_pos q]
  let d : Data := ⟨fun q => bits (N q),bits_mono.comp hm,
    fun q r => down (N q) (p.F r),p.F,err⟩
  refine ⟨⟨d,(fun q => p.firstTable (N q)),(fun q => p.otherTable (N q)),N,hm,
    fun q => lt_of_le_of_lt (Nat.zero_le _) (hu q),fun _ => rfl,rfl,
    fun _ _ => ⟨_,rfl⟩, fun _ _ => p.grid_tables hp _ _,fun _ _ => p.grid_admissible hp _ _,
    fun _ _ _ => p.firstTable_bound _ _ _, fun _ _ _ => p.otherTable_bound _ _ _,
    ?_,?_,fun q r y hy => ((hg q).recv r y hy).le,fun q j hj r => ((hg q).tests j hj r).le,
    fun q => (hg q).error⟩⟩
  · intro q r
    change p.cost (p.gridA (N q) r) (p.gridB (N q) r) ≤
      (down (N q) (p.F (cut (N q) r)):ℝ)+η q/2
    have h₁ := (hg q).cost r
    have h₂ := (abs_lt.mp ((hg q).score r)).1
    unfold tau at h₁ h₂
    linarith [eta_pos q]
  intro q r x hx hu'
  exact ((hg q).row r x hx hu').le.trans (by linarith [tau_pos q])

namespace StageTables
variable {p} (w : p.StageTables)

theorem squares : rationalSquare w.e :=
  ⟨⟨w.N,w.increasing,w.positive,w.width⟩,w.rational⟩

theorem local_approx : p.ApproxTables w.e w.S w.h p.tableBound := by
  refine ⟨p.tableBound_pos,w.adm,fun n r => w.signal n _,fun n r => w.recv n _,?_,?_⟩
  · intro M ε he
    filter_upwards [high_stage M,tau_zero.eventually (gt_mem_nhds he)] with q hq hu
    exact fun r y hy => (w.localH q r y (hy.trans hq)).trans_lt hu
  intro x hx ε he
  filter_upwards [high_stage |x|,tau_zero.eventually (gt_mem_nhds (show 0 < ε/9 by positivity))]
    with q hq hu
  intro r
  have hv : p.missed (w.N q) x := fun j _ he => hx ⟨j,he.symm⟩
  exact (w.row q r x hq hv).trans_lt (by linarith)

def U (q : ℕ) := w.S q (w.e.seq (q+1))
def d (q : ℕ) := w.h q (w.e.seq (q+1))

theorem along : p.Along w.e w.U w.d p.tableBound := by
  have h (q : ℕ) := (w.e.rule q).1.1
  have hU (q : ℕ) : via w.e w.S q (w.e.seq (q+1)) = w.U q := by rw [via,h];rfl
  have hd (q : ℕ) : via w.e w.h q (w.e.seq (q+1)) = w.d q := by rw [via,h];rfl
  refine ⟨p.tableBound_pos,?_,?_,fun q => w.signal q _,fun q => w.recv q _,?_,?_,?_⟩
  · intro q
    rw [← hU,← hd]
    exact w.adm _ _
  · intro q
    rw [← hU,← hd]
    exact w.cost _ _
  · intro M ε he
    filter_upwards [w.local_approx.loc M ε he] with q hq
    rw [← hd]
    exact hq _
  · intro x hx
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [w.local_approx.row x hx ε he] with q hq
    rw [Real.dist_eq,sub_zero,← hU]
    exact hq _
  intro j
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_ge_atTop j,tau_zero.eventually (gt_mem_nhds he)] with q hq hs
  rw [Real.dist_eq,sub_zero,← hU]
  exact (w.prescribed q j hq _).trans_lt hs
end StageTables
end Wits.Gaussian.Parameters

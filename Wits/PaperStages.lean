/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Doubling
public import Wits.PaperConstruction

@[expose] public section
/- Appendix C. Pad a prefix without losing any estimate for the
   shorter prefix. Keep the plan, the scores, and both tables together.
   Rational values here are existential, rounded from real integrals. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Grid Cutoff
set_option maxHeartbeats 1250000
variable {p : Parameters}

namespace Plan
variable (w : p.Plan)

theorem large_m : Tendsto w.m atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b^2)] with q hq
  nlinarith [(w.cutoff_checks q).late]

theorem inside (M : ℝ) : ∀ᶠ q in atTop, M ≤ (w.m q : ℝ)/8 := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp w.large_m).eventually
    (eventually_ge_atTop (8*M))] with q hq
  change 8*M ≤ (w.m q:ℝ) at hq
  linarith

theorem included (j : ℕ) :
    ∀ᶠ q in atTop, p.includedAt (w.m q) (gridN (w.m q)) j := by
  filter_upwards [w.inside |p.x j|,eventually_ge_atTop j] with q hq hj
  refine ⟨?_,hq⟩
  unfold gridN
  nlinarith [(w.cutoff_checks q).late]

theorem extension (q : ℕ) (r : Bits) :
    rank r (2*(gridN (w.m q))^2) = rank (trunc (w.width q) r) (2*(gridN (w.m q))^2) := by
  have h : 2*(gridN (w.m q))^2 ≤ w.width q := by
    unfold width
    gcongr
    exact (w.dimensions q).1
  exact agree_rank fun i hi => by rw [trunc,if_pos (hi.trans_le h)]

structure Output where
  e : Data
  S : Tables
  h : Tables
  dims : e.width = w.width
  obj : e.F = p.F
  rational : ∀ q r, ∃ v : ℚ, e.score q r = v
  finite : ∀ q r, RationalStep (S q r) ∧ RationalStep (h q r)
  eval : ∀ q r, ∃ v : ℚ, e.scoreAt q r = v ∧
    p.Evaluation q (w.m q) r v (via e S q r) (via e h q r)

theorem implementation (he : p.enumerates) : Nonempty w.Output := by
  choose f U d h using fun q s =>
    p.uniform_grid_stage (p.rational_list he) he.1 (w.cutoff_checks q) s
  have hg (q) (r) := h q (trunc (w.width q) r) r (w.extension q r)
  let e : Data := ⟨w.width,w.width_growing,fun q r => (f q r:ℝ),p.F,
    fun q r => (hg q r).score.trans (by unfold tau; linarith [eta_pos q])⟩
  exact ⟨⟨e,U,d,rfl,rfl,fun _ _ => ⟨_,rfl⟩,fun q r => (h q r r rfl).finite,
    fun q r => ⟨_,rfl,hg q r⟩⟩⟩
end Plan

def growthCap (p : Parameters) := p.D+1/p.k+1+(2*(p.σ+1)+1)

namespace Plan.Output
variable {w : p.Plan} (t : w.Output)
theorem squares : rationalSquare t.e := by
  refine ⟨⟨w.N,w.growing,?_,fun q => by rw [t.dims];rfl⟩,t.rational⟩
  intro q
  apply lt_of_lt_of_le _ (w.dimensions q).1
  have := (p.from_checks (w.cutoff_checks q)).1
  unfold gridN
  positivity

theorem cost (q r) :
    p.cost (via t.e t.S q r) (via t.e t.h q r) ≤ t.e.scoreAt q r + η q/2 := by
  obtain ⟨v,hv,he⟩ := t.eval q r
  rw [hv]
  exact he.cost.trans (by unfold tau; linarith [eta_pos q])

theorem approximation : p.ApproxTables t.e t.S t.h p.growthCap := by
  have hk := p.hk
  have hd : 0 < p.D := p.family.hd
  have hs := p.hs
  refine ⟨by unfold growthCap; positivity,fun q r => (t.eval q r).choose_spec.2.adm,?_,?_,?_,?_⟩
  · intro q r x
    apply ((t.eval q r).choose_spec.2.sig x).trans
    unfold growthCap
    linarith
  · intro q r y
    apply ((t.eval q r).choose_spec.2.receiver.growth y).trans
    unfold growthCap
    linarith [one_div_pos.mpr hk]
  · intro M ε he
    filter_upwards [w.inside M,tau_zero.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))]
      with q hq ht
    intro r y hy
    have hm := Nat.cast_nonneg (α := ℝ) (w.m q)
    apply ((t.eval q r).choose_spec.2.receiver.uniform y (by linarith)).trans_lt
    unfold precision
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (div_le_self (tau_pos q).le (by linarith : 1 ≤ 20*((w.m q:ℝ)+(p.σ+1)+1))) zero_le_two)
      (by linarith)
  intro x hx ε he
  filter_upwards [w.inside |x|,tau_zero.eventually (gt_mem_nhds (show 0 < ε/9 by positivity))]
    with q hq ht
  intro r
  have hv : p.missed (gridN (w.m q)) x := fun j _ h => hx ⟨j,h.symm⟩
  have hg : 0 ≤ p.gap r x (via t.e t.S q r x) := sub_nonneg.mpr ((p.signal_last r x).1 _)
  rw [abs_of_nonneg hg]
  exact ((t.eval q r).choose_spec.2.gap x hq hv).trans_lt (by linarith)

def U (q : ℕ) := t.S q (t.e.seq (q+1))
def d (q : ℕ) := t.h q (t.e.seq (q+1))

theorem along : p.Along t.e t.U t.d p.growthCap := by
  have h (q : ℕ) := (t.e.rule q).1.1
  have hU (q : ℕ) : via t.e t.S q (t.e.seq (q+1)) = t.U q := by rw [via,h];rfl
  have hh (q : ℕ) : via t.e t.h q (t.e.seq (q+1)) = t.d q := by rw [via,h];rfl
  have ha := t.approximation
  refine ⟨ha.pos,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q
    rw [← hU,← hh]
    exact ha.adm _ _
  · intro q
    rw [← hU,← hh]
    exact t.cost _ _
  · intro q
    rw [← hU]
    exact ha.sig _ _
  · intro q
    rw [← hh]
    exact ha.recv _ _
  · intro M ε he
    filter_upwards [ha.loc M ε he] with q hq
    rw [← hh]
    exact hq _
  · intro x hx
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [ha.row x hx ε he] with q hq
    rw [Real.dist_eq,sub_zero,← hU]
    exact hq _
  intro j
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [w.included j,tau_zero.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))]
    with q hq ht
  rw [Real.dist_eq,sub_zero,← hU]
  exact ((t.eval q _).choose_spec.2.prescribed j hq).trans_lt (by linarith)
end Plan.Output
end Wits.Gaussian.Parameters

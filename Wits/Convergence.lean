/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ActionLimits
public import Wits.JointEnvelope

@[expose] public section
/- Theorem 4.1, analytic conclusions. Index q in the table corresponds
   to stage q+1. Data.err is the score estimate, Along lists the remaining
   estimates from Lemma 4.3 actually used by the proof. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Actions
set_option maxHeartbeats 1100000

variable (p : Parameters)

structure Along (e : Data) (S h : ℕ → ℝ → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  adm : ∀ n, Admissible p.source (S n) (h n)
  cost : ∀ n, p.cost (S n) (h n) ≤ e.scoreAt n (e.seq (n+1)) + η n/2
  signal : ∀ n x, |S n x| ≤ 2*|x|+B
  receive : ∀ n y, |h n y| ≤ 2*|y|+B
  localH : p.localApprox h (fun n => e.seq (n+1))
  localS : ∀ x ∉ range p.x,
    Tendsto (fun n => p.gap (e.seq (n+1)) x (S n x)) atTop (𝓝 0)
  points : ∀ j, Tendsto (fun n => S n (p.x j)-p.family.tests.V (e.seq (n+1)) j) atTop (𝓝 0)

def recovery (S : ℕ → ℝ → ℝ) (r : Bits) := ∀ x : ℝ,
  ∃ A : ℕ → ℝ, (∀ j, Tendsto (fun q => (2:ℝ)^j *
      (∫ t in x..x+(1/2:ℝ)^j, S q t-t)) atTop (𝓝 (A j))) ∧
      Tendsto A atTop (𝓝 (p.T r x-x))

theorem theorem_4_1_limits (e : Data) (hf : e.F = p.F)
    {S h : ℕ → ℝ → ℝ} {B : ℝ} (a : p.Along e S h B) :
    (∀ n, let L := e.z n-η n/2
          let U := e.z n+7*η n/2
          L ≤ p.optimum ∧ p.optimum ≤ p.cost (S n) (h n) ∧
          p.cost (S n) (h n) ≤ U ∧ U-L ≤ (1/2:ℝ)^(n+1)) ∧
    Tendsto (fun n => p.cost (S n) (h n)) atTop (𝓝 p.optimum) ∧
    ∃ r, Tendsto e.seq atTop (𝓝 r) ∧ (∀ t, p.F t = p.optimum → Before r t) ∧
      Admissible p.source (p.T r) (p.d r) ∧ p.cost (p.T r) (p.d r) = p.optimum ∧
      (∀ U d, Admissible p.source U d → p.cost (p.T r) (p.d r) ≤ p.cost U d) ∧
      (∀ x, ContinuousAt (p.T r) x ∨ x ∈ range p.x →
         Tendsto (fun n => S n x) atTop (𝓝 (p.T r x))) ∧
      (∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, |y| ≤ M → |h n y-p.d r y| < ε) ∧
      (∀ y, Tendsto (fun n => h n y) atTop (𝓝 (p.d r y))) ∧
      Tendsto (fun n => p.mse (S n) (h n) (p.T r) (p.d r)) atTop (𝓝 0) ∧
      p.recovery S r := by
  obtain ⟨hl,hj⟩ := p.table_bounds e hf S h a.adm a.cost
  obtain ⟨r,ht,hr,_,ha,ho,hu,hv,hc⟩ := p.selected_solution e hf
  have ht' : Tendsto (fun n => e.seq (n+1)) atTop (𝓝 r) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hd := p.receiver_limit ht' a.localH
  have hs := p.signal_limit_ae ht' a.signal a.localS
  have hm (n) := (a.adm n).sig
  refine ⟨hl,hj,r,ht,hr,ha,ho,hu,?_,hd,?_,
    p.mse_limit a.nonneg a.signal a.receive hm (fun n => (a.adm n).recv) (hs p.source) hd,?_⟩
  · intro x hx
    by_cases hmem : x ∈ range p.x
    · obtain ⟨j,rfl⟩ := hmem
      exact p.prescribed_limit ht' j (hv j) (a.points j)
    exact p.limit_of_gap ht' (fun n => a.signal n x) (a.localS x hmem)
      (p.unique_at_continuity (hx.resolve_right hmem))
  · intro y
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hd |y| ε hε] with n hn
    rw [Real.dist_eq]
    exact hn y le_rfl
  · intro x
    refine Data.pointwise_formula (b := fun z => 3*|z|+B)
      (p.strict_decoded r).monotone hc hm (hs volume) (by fun_prop) ?_ x
    intro n z
    rw [sub_eq_add_neg]
    have ht₁ := abs_add_le (S n z) (-z)
    rw [abs_neg] at ht₁
    exact ht₁.trans ((add_le_add (a.signal n z) le_rfl).trans_eq (by ring))

/-- A continuous decoder into the two executed actions in mean square.
    No scores, complexity or table implementation hypotheses are needed. -/
theorem decoded_mse {s : ℕ → Bits} {r : Bits} (ht : Tendsto s atTop (𝓝 r)) :
    Tendsto (fun n => p.mse (p.T (s n)) (p.d (s n)) (p.T r) (p.d r)) atTop (𝓝 0) := by
  let B := max p.D (2*(p.σ+1))
  have hb : 0 ≤ B := le_trans (show 0 ≤ p.D from p.family.hd.le) (le_max_left _ _)
  have hs (n : ℕ) (x : ℝ) : |p.T (s n) x| ≤ 2*|x|+B :=
    (p.decoded_bound (s n) x).trans (by unfold B; gcongr; exact le_max_left _ _)
  have hd (n : ℕ) (y : ℝ) : |p.d (s n) y| ≤ 2*|y|+B :=
    (trial_bound p.hs (profile (s n)) y).trans (by unfold B; gcongr; exact le_max_right _ _)
  have ha := p.signal_limit_ae ht hs (fun x _ => by
    have hg (n) : p.gap (s n) x (p.T (s n) x) = 0 := sub_self _
    simp_rw [hg]
    exact tendsto_const_nhds) p.source
  exact p.mse_limit hb hs hd (fun n => (p.decoded (s n)).1.sig)
    (fun n => (p.decoded (s n)).1.recv) ha (on_compact (f := p.d) p.d_joint ht)

theorem selected_mse :
    ∃ e : Data, e.F = p.F ∧ rationalSquare e ∧
      ∃ r, Admissible p.source (p.T r) (p.d r) ∧ p.cost (p.T r) (p.d r) = p.optimum ∧
      Tendsto (fun n => p.mse (p.T (e.seq n)) (p.d (e.seq n)) (p.T r) (p.d r))
        atTop (𝓝 0) := by
  obtain ⟨e,hf,hr,r,ht,_,_,ha,hc,_⟩ := p.selected_minimizer
  exact ⟨e,hf,hr,r,ha,hc,p.decoded_mse ht⟩
end Wits.Gaussian.Parameters

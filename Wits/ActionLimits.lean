/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FiniteTests
public import Wits.Strictness

@[expose] public section
/- Section 4.1. The analytic passage from the estimates of Lemma 4.3
   to action limits, and its application to the exact decoded policies. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Actions
set_option maxHeartbeats 450000

theorem on_compact {α : Type} [TopologicalSpace α] {f : α → ℝ → ℝ}
    (hc : Continuous (Function.uncurry f)) {u : ℕ → α} {r : α}
    (hu : Tendsto u atTop (𝓝 r)) (M ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, |x| ≤ M → |f (u n) x - f r x| < ε := by
  let A := Icc (-M) M
  let g := fun a x => |f a x - f r x|
  have hg : Continuous (Function.uncurry g) :=
    (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).abs
  have hs := isCompact_Icc (a := -M) (b := M) |>.continuous_sSup (f := g) hg
  by_cases hn : A.Nonempty
  · have h0 : sSup (g r '' A) < ε := by
      apply lt_of_le_of_lt _ hε
      refine csSup_le (hn.image _) ?_
      rintro _ ⟨v,_,rfl⟩
      simp [g]
    filter_upwards [((hs.tendsto r).comp hu).eventually (gt_mem_nhds h0)] with n h
    intro x hx
    have hb : BddAbove (g (u n) '' A) :=
      isCompact_Icc.bddAbove_image (hg.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact lt_of_le_of_lt (le_csSup hb ⟨x,abs_le.mp hx,rfl⟩) h
  exact .of_forall fun _ x hx => (hn ⟨x,abs_le.mp hx⟩).elim

variable (p : Parameters)

def gap (s : Bits) (x v : ℝ) :=
  row (p.k^2) (R (p.d s)) x v - p.family.leastRow (profile s) x

theorem gap_joint (x : ℝ) : Continuous (fun q : Bits × ℝ => p.gap q.1 x q.2) := by
  have h := p.risk_joint.comp ((profile_cont.comp (continuous_fst (Y := ℝ))).prodMk continuous_snd)
  exact ((continuous_const.mul ((continuous_snd.sub continuous_const).pow 2)).add h).sub
    (((p.family.leastRow_cont p.risk_joint x).comp profile_cont).comp continuous_fst)

theorem d_joint : Continuous (fun q : Bits × ℝ => p.d q.1 q.2) :=
  (trial_joint p.σ).comp ((profile_cont.comp continuous_fst).prodMk continuous_snd)

theorem limit_of_gap {s : ℕ → Bits} {r : Bits} (ht : Tendsto s atTop (𝓝 r))
    {x M : ℝ} {v : ℕ → ℝ} (hb : ∀ n, |v n| ≤ M)
    (he : Tendsto (fun n => p.gap (s n) x (v n)) atTop (𝓝 0))
    (hu : ∀ w, Opt (p.k^2) (R (p.d r)) x w → w = p.T r x) :
    Tendsto v atTop (𝓝 (p.T r x)) := by
  have hf : Continuous (Function.uncurry (fun b u => p.gap b x u)) := p.gap_joint x
  have hg := (p.gap_joint x).comp ((show Continuous (fun _ : ℝ => r) from continuous_const).prodMk continuous_id)
  refine uniform_row_to_action (a := p.T r x) (M := M) (v := v) (G := p.gap r x) (g := fun n => p.gap (s n) x)
    hg ?_ (.of_forall hb)
    (fun _ hε => he.eventually (gt_mem_nhds hε)) ?_
  · intro w hw
    apply hu w
    exact fun z => (sub_nonpos.mp hw).trans ((p.signal_last r x).1 z)
  · intro ε hε
    filter_upwards [on_compact hf ht M ε hε] with n hn
    exact fun y hy => (abs_sub_comm _ _).trans_lt (hn y hy)

theorem unique_at_continuity {r : Bits} {x : ℝ} (hc : ContinuousAt (p.T r) x)
    (w : ℝ) (hw : Opt (p.k^2) (R (p.d r)) x w) : w = p.T r x := by
  have hm := (p.strict_decoded r).monotone
  have he := tendsto_nhds_unique (hm.tendsto_nhdsLT x)
    (hc.continuousWithinAt (s := Iio x))
  have h := (least_trace p.Kpos (p.family.cont (profile r))
    (fun z => (p.signal_last r z).1) x).2 w hw
  exact le_antisymm ((p.signal_last r x).2 w hw) (he.ge.trans h)

def localApprox (h : ℕ → ℝ → ℝ) (s : ℕ → Bits) : Prop :=
  ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, |y| ≤ M → |h n y - p.d (s n) y| < ε

theorem receiver_limit {s : ℕ → Bits} {r : Bits} (ht : Tendsto s atTop (𝓝 r))
    {h : ℕ → ℝ → ℝ} (ha : p.localApprox h s) :
    ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, |y| ≤ M → |h n y-p.d r y| < ε := by
  intro M ε hε
  filter_upwards [ha M (ε/2) (by positivity),
    on_compact (f := p.d) p.d_joint ht M (ε/2) (by positivity)] with n h1 h2
  intro y hy
  exact lt_of_le_of_lt (abs_sub_le _ (p.d (s n) y) _) (by linarith [h1 y hy,h2 y hy])

theorem signal_limit_ae {s : ℕ → Bits} {r : Bits} (ht : Tendsto s atTop (𝓝 r))
    {S : ℕ → ℝ → ℝ} {B : ℝ} (hb : ∀ n x, |S n x| ≤ 2*|x|+B)
    (hg : ∀ x ∉ range p.x, Tendsto (fun n => p.gap (s n) x (S n x)) atTop (𝓝 0))
    (μ : Measure ℝ) [NullSingletonClass μ] :
    ∀ᵐ x ∂μ, Tendsto (fun n => S n x) atTop (𝓝 (p.T r x)) := by
  have hn := ((ties_countable p.Kpos (R (p.d r))).union (countable_range p.x)).measure_zero μ
  have hall : ∀ᵐ x ∂μ, x ∉ {x | ∃ a b, Opt (p.k^2) (R (p.d r)) x a ∧ Opt (p.k^2) (R (p.d r)) x b ∧ a < b} ∪ range p.x :=
    ae_iff.mpr (by simpa only [not_not] using! hn)
  filter_upwards [hall] with x hx
  refine p.limit_of_gap ht (fun n => hb n x) (hg x fun h => hx (Or.inr h)) ?_
  intro w hw
  have hv := p.signal_last r x
  exact le_antisymm (hv.2 _ hw) (not_lt.mp (fun hl => hx (Or.inl ⟨w,p.T r x,hw,hv.1,hl⟩)))

theorem prescribed_limit {s : ℕ → Bits} {r : Bits} (ht : Tendsto s atTop (𝓝 r))
    {S : ℕ → ℝ → ℝ} (j : ℕ)
    (hv : p.family.tests.V r j = p.T r (p.x j))
    (hs : Tendsto (fun n => S n (p.x j)-p.family.tests.V (s n) j) atTop (𝓝 0)) :
    Tendsto (fun n => S n (p.x j)) atTop (𝓝 (p.T r (p.x j))) := by
  have hc : Continuous (fun r => p.family.tests.V r j) := continuous_const.mul (strand_cont true j)
  simpa [hv] using hs.add ((hc.tendsto r).comp ht)
end Wits.Gaussian.Parameters

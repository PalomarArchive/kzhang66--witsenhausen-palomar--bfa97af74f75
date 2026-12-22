/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteDrop

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
/- A first strict drop argument. No enumeration of the gaps and no
   continuity assumption at the state where the crossing occurs. -/
def across (T : ℝ → ℝ) (r H : ℝ) :=
  ∀ x y : ℝ, x < r → r < y → H ≤ T y-T x

theorem crossing {a b : ℝ} {F T : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hu : d ≤ 0.0402)
    (ha : 0 < a) (hab : a ≤ b) (hm : Monotone T)
    (hc : ∀ x ≥ a, |T x-x| ≤ cone d*x)
    (hf : F b < F a)
    (hs : ∀ x ≥ a, ∀ y ≥ x, F y < F x → 1.125*d*((T x+T y)/2) < T y-T x) :
    ∃ r ∈ Icc a b, across T r (1.076*d*r) := by
  let A := {x | x ∈ Icc a b ∧ F x < F a}
  have hn : A.Nonempty := ⟨b,⟨hab,le_rfl⟩,hf⟩
  have hl : a ∈ lowerBounds A := fun _ he => he.1.1
  let r := sInf A
  have h0 : a ≤ r := le_csInf hn hl
  have h1 : r ≤ b := csInf_le ⟨a,hl⟩ (show b ∈ A from ⟨⟨hab,le_rfl⟩,hf⟩)
  have hr := ha.trans_le h0
  refine ⟨r,⟨h0,h1⟩,?_⟩
  intro x y hx hy
  let z := max a (max x (0.998*r))
  have hxz : x ≤ z := le_trans (le_max_left _ _) (le_max_right _ _)
  have haz : a ≤ z := le_max_left _ _
  have hzr : z ≤ r := max_le h0 (max_le hx.le (by linarith))
  have h2 : F a ≤ F z := by
    rcases h0.eq_or_lt with h|h
    · rw [le_antisymm (hzr.trans h.ge) haz]
    have h3 : z < r := max_lt h (max_lt hx (by linarith))
    by_contra! h4
    exact (not_le.mpr h3) (csInf_le ⟨a,hl⟩ (show z ∈ A from ⟨⟨haz,hzr.trans h1⟩,h4⟩))
  obtain ⟨w,hw,hw'⟩ := exists_lt_of_csInf_lt hn hy
  have hzw := hzr.trans (csInf_le ⟨a,hl⟩ hw)
  have h4 := hs z haz w hzw (hw.2.trans_le h2)
  exact (large_jump hd hu hr (le_trans (le_max_right _ _) (le_max_right _ _))
    (hc _ haz) (hm hzw) h4).trans (sub_le_sub (hm hw'.le) (hm hxz))

theorem positive_side {p : Parameters} {T h : ℝ → ℝ} (hp : Policy p T h)
    (hk : p.k ≤ 0.21) (hd : rate p ≤ 0.0402) :
    ∀ᶠ s : ℝ in atTop, ∃ r ∈ Ioo s (2*s), across T r (1.076*rate p*r) := by
  have hm := mono_choice p.Kpos hp.opt
  have ht : Tendsto T atTop atTop := (chosen_unbounded p.Kpos hp.opt).1
  obtain ⟨B,hB⟩ := eventually_atTop.mp (((tail_cone hp hk hd).and
    (step_on_graph hp hk hd)).and (ht.eventually (tail_log hp hk hd)))
  let μ := p.source.map T
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hp.adm.sig.aemeasurable).mpr inferInstance
  have hμ : Integrable (fun x : ℝ => x^2) μ := (signal_moment p.source_moment.1 hp.adm).2.1
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop B] with s hs hbs
  let a := 1.001*s
  let b := 1.999*s
  have ha : s < a := by unfold a;linarith
  have hb : b < 2*s := by unfold b;linarith
  have hab : a ≤ b := by unfold a b;linarith
  have hh (x) (hx : a ≤ x) := hB x (le_trans (hbs.trans ha.le) hx)
  have h1 := hh a le_rfl
  have h2 := hh b hab
  have hu := ratio_inside hd hs.le h1.1.1.2.1 h2.1.1.2.1
  have hf := strict_drop (μ := μ) (rate_pos p) h1.1.2.1 h2.1.2.1 hu h1.2.1 h2.2.2
  have h3 : ∀ x ≥ a, ∀ y ≥ x, potential μ (rate p) (T y) < potential μ (rate p) (T x) →
      1.125*rate p*((T x+T y)/2) < T y-T x := by
    intro x hx y hy hxy
    apply separation (rate_pos p) (hm hy) hxy
    rw [ell_eq hμ,ell_eq hμ,add_sub_add_left_eq_sub]
    exact (hh x hx).1.2.2 _ (hm hy)
  obtain ⟨r,hr,hcross⟩ := crossing (F := fun x => potential μ (rate p) (T x))
    (rate_pos p) hd (hs.trans ha) hab hm (fun x hx => (hh x hx).1.1.2.1) hf h3
  exact ⟨r,⟨ha.trans_le hr.1,hr.2.trans_lt hb⟩,hcross⟩
end Wits.Gaussian.Remote

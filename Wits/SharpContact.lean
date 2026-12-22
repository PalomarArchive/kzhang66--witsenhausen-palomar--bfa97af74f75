/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpLower

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}
open Central
variable {i : Bool} {c : jumps T} {C : Finset (jumps T)} {r e b : ℝ}

theorem compact_jumps (ht : T ∈ p.canonical) (R : ℝ) :
    ∃ C : Finset (jumps T), ∀ c : jumps T, |c.1| ≤ R → c ∈ C := by
  classical
  obtain ⟨E,hE,hx⟩ := (p.lemma_2_2 ht.1 ht.2.1 ht.2.2).2.2.2.2.2.2.1 (-R) R
  have he : {c : jumps T | |c.1| ≤ R}.Finite := by
    apply (hE.preimage (f := (Subtype.val : jumps T → ℝ)) Subtype.val_injective.injOn).subset
    intro c hc
    by_contra hn
    have hh := Remote.contact_at_continuity ht (EventuallyEq.rfl : T =ᵐ[p.source] T)
      (hx c.1 (abs_le.mp hc) hn).1.continuousAt
    exact (show leftSignal T c.1 < T c.1 from c.2).ne hh.symm
  exact ⟨he.toFinset,fun _ h => he.mem_toFinset.mpr h⟩

theorem support_side (ht : T ∈ p.canonical) (hu : u ∈ closure (range T)) (x : ℝ) :
    u ≤ leftSignal T x ∨ T x ≤ u := by
  have hm := (target ht).inc.monotone
  suffices he : closure (range T) ⊆ Iic (leftSignal T x) ∪ Ici (T x) from he hu
  apply closure_minimal _ (isClosed_Iic.union isClosed_Ici)
  rintro _ ⟨y,rfl⟩
  rcases lt_or_ge y x with h|h
  · exact .inl (le_csSup (hm.map_bddAbove bddAbove_Iio) ⟨y,h,rfl⟩)
  exact .inr (hm h)

theorem contact_end (ht : T ∈ p.canonical) (hu : u ∈ closure (range T))
    (hz : charge p T x u = 0) : u = leftSignal T x ∨ u = T x := by
  have hd : 0 < dens p x := gaussianPDFReal_pos _ _ _ p.Vpos
  have ho := (Remote.canonical_policy ht).opt
  have hx : Opt (p.k^2) (R (p.fit T)) x u := by
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hd.ne')
    exact fun w => he.le.trans (ho x w)
  rcases support_side ht hu x with h|h
  · left;apply le_antisymm h
    apply csSup_le (nonempty_Iio.image _)
    rintro _ ⟨y,hy,rfl⟩
    exact ordered p.Kpos hy (ho y) hx
  right;apply le_antisymm _ h
  apply ge_of_tendsto (ht.2.2 x)
  exact eventually_mem_nhdsWithin.mono fun y hy => ordered p.Kpos hy hx (ho y)

def opposite {T : ℝ → ℝ} (c : jumps T) (u v : ℝ) :=
  (leftSignal T c.1 < u ∧ v < T c.1) ∨ (u < T c.1 ∧ leftSignal T c.1 < v)

theorem cross_penalty (ht : T ∈ p.canonical) (hu : u ∈ closure (range T))
    (h : opposite c u (T x)) :
    2*p.k^2*width c*|x-c.1| ≤ toll p T x u := by
  have ho := (Remote.canonical_policy ht).opt
  have he : row (p.k^2) (R (p.fit T)) c.1 (leftSignal T c.1) =
      row (p.k^2) (R (p.fit T)) c.1 (T c.1) := (p.branch_conditions ht c.1).2
  have hm := (target ht).inc
  have hk := p.Kpos
  unfold toll width
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have hx := hm.lt_iff_lt.mp h2
    have hu' := (support_side ht hu c.1).resolve_left (not_le.mpr h1)
    rw [abs_of_neg (sub_neg.mpr hx)]
    linarith only [exchange (p.k^2) (R (p.fit T)) x c.1 u (leftSignal T c.1),
      he, ho c.1 u,ho x (leftSignal T c.1),mul_nonneg
        (mul_nonneg hk.le (sub_nonneg.mpr hx.le)) (sub_nonneg.mpr hu')]
  have hx : c.1 ≤ x := le_of_not_gt fun h => not_le.mpr h2
    (le_csSup (hm.monotone.map_bddAbove bddAbove_Iio) ⟨x,h,rfl⟩)
  have hu' := (support_side ht hu c.1).resolve_right (not_le.mpr h1)
  rw [abs_of_nonneg (sub_nonneg.mpr hx)]
  linarith only [exchange (p.k^2) (R (p.fit T)) x c.1 u (T c.1),ho c.1 u,ho x (T c.1),
    mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hx)) (sub_nonneg.mpr hu')]

end Wits.Gaussian.Sharp

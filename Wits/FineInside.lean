/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineBudget
public import Wits.FineShort

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {C d f W e : ℝ} {I J : Set ℝ} {M : ℕ}

theorem inside_slack (ht : T ∈ p.canonical) (hab : a < b) (hc : Ioo a b ⊆ clear T)
    (he : 0 < e) : Supply p T (Ioc a b) (bill p T a b + e*(b-a+2)) := by
  let H := {y | y ∈ Icc a b ∧ Supply p T (Ioc a y) (bill p T a y + e*(y-a+1))}
  obtain ⟨δ,hδ,hshort⟩ := small_budget ht a b he
  obtain ⟨z,hz,hz'⟩ := exists_between (lt_min hab (lt_add_of_pos_right a hδ))
  obtain ⟨hzb,hza⟩ := lt_min_iff.mp hz'
  have hzH : z ∈ H := by
    refine ⟨⟨hz.le,hzb.le⟩,(hshort _ _ le_rfl hz.le hzb.le (by linarith)).increase ?_⟩
    linarith only [bill_nn ht a z,mul_nonneg he.le (sub_nonneg.mpr hz.le)]
  have hn : H.Nonempty := ⟨z,hzH⟩
  have hb : BddAbove H := ⟨b,fun _ h => h.1.2⟩
  have hs : a < sSup H := hz.trans_le (le_csSup hb hzH)
  have hl : sSup H ≤ b := csSup_le hn (fun _ h => h.1.2)
  have heq : sSup H = b := by
    by_contra hne
    have hl' := hl.lt_of_ne hne
    obtain ⟨l,u,hlu,hg⟩ := budget_local ht (hc ⟨hs,hl'⟩) he
    obtain ⟨x,hx,hx'⟩ := exists_lt_of_lt_csSup hn hlu.1
    obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hl' hlu.2)
    obtain ⟨hyb,hyu⟩ := lt_min_iff.mp hy'
    have hxy := (le_csSup hb hx).trans hy.le
    have hyH : y ∈ H := by
      refine ⟨⟨hs.le.trans hy.le,hyb.le⟩,?_⟩
      apply (hx.2.join (hg x y hx' hxy hyu) ht hx.1.1 hxy).increase
      rw [bill_link ht hx.1.1 hxy]
      exact le_of_eq (by ring)
    exact (not_le.mpr hy) (le_csSup hb hyH)
  obtain ⟨x,hx,hx'⟩ := exists_lt_of_lt_csSup hn (show b-δ < sSup H by rw [heq];linarith)
  apply (hx.2.join (hshort _ _ hx.1.1 hx.1.2 le_rfl (by linarith)) ht hx.1.1 hx.1.2).increase
  rw [bill_link ht hx.1.1 hx.1.2]
  linarith only [bill_nn ht x b,mul_nonneg he.le (sub_nonneg.mpr hx.1.2)]

theorem inside (ht : T ∈ p.canonical) (hab : a ≤ b) (hc : Ioo a b ⊆ clear T) :
    Supply p T (Ioc a b) (bill p T a b) := by
  rcases hab.eq_or_lt with rfl|h
  · simpa [bill] using Supply.empty p T
  intro B hb
  have hp : 0 < b-a+2 := by linarith
  apply inside_slack ht h hc (div_pos (sub_pos.mpr hb) (mul_pos (by norm_num : (0:ℝ)<2) hp)) B
  rw [div_mul_eq_mul_div,mul_div_mul_right _ _ hp.ne']
  linarith

end Wits.Gaussian.Fine

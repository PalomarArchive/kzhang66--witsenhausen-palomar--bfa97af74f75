/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WidePack
public import Wits.WideSheet

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {g : Set ℝ} {e : ℝ → ℝ} {c L ρ σ : ℝ} {i j : ℕ}
variable {δ β : ℝ}

theorem stack (hs : apart β δ d g e) (hf : Test F B)
    (hb : 0 < β) (hd : 0 < L) (hl : δ+w < L) (hu : n*L < d)
    (ht : 0 < t) (hu' : t ≤ 1) (hw : w ≤ t) (hc : ∀ i < n, |shiftBy β L i| ≤ t)
    (q : ℝ × ℝ) :
    ∑ i ∈ Finset.range n, strip F g e w (shiftBy β L i) q ≤ peak F t q := by
  by_cases h : ∃ i < n, band g e w (shiftBy β L i) q
  · obtain ⟨i,hi,hi'⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · exact (strip_bounds hf ht hu' hw (hc i hi) g e q).2
    intro j hj hne
    have hn : ¬band g e w (shiftBy β L j) q := by
      intro hj'
      rcases lt_or_gt_of_ne hne with h|h
      · exact exclude hs hb hd hl hu h hi hj' hi'
      exact exclude hs hb hd hl hu h (Finset.mem_range.mp hj) hi' hj'
    exact indicator_of_notMem (show q ∉ {q | band g e w (shiftBy β L j) q} from hn) _
  rw [Finset.sum_eq_zero]
  · exact (peak_bounds hf (by rwa [abs_of_pos ht]) q).1
  intro i hi
  exact indicator_of_notMem (show q ∉ {q | band g e w (shiftBy β L i) q} from
    fun h' => h ⟨i,Finset.mem_range.mp hi,h'⟩) _

theorem stack_bound (hs : apart β δ d g e) (hf : Test F B)
    (hg : MeasurableSet g) (he : Measurable e)
    (hb : 0 < β) (hd : 0 < L) (hl : δ+w < L) (hu : n*L < d)
    (ht : 0 < t) (hu' : t ≤ 1) (hw' : 0 < w) (hw : w ≤ t)
    (hc : ∀ i < n, |shiftBy β L i| ≤ t) :
    (n:ℝ)*w*(∫ x in g, F (x,e x) ∂noise) ≤ area F t := by
  have hi (i) (h : i ∈ Finset.range n) :=
    strip_int hf hg he ht hu' hw (hc i (Finset.mem_range.mp h))
  have hh := integral_mono (integrable_finsetSum _ hi)
    (peak_int hf (by rwa [abs_of_pos ht] : |t| ≤ 1))
    (stack hs hf hb hd hl hu ht hu' hw hc)
  rw [integral_finsetSum _ hi] at hh
  apply le_trans _ hh
  rw [mul_assoc,← Finset.card_range n,← nsmul_eq_mul,← Finset.sum_const]
  simp only [Finset.card_range]
  apply Finset.sum_le_sum
  intro i h
  exact (sheet_mass hg hw' (hi i h)).symm.le
end Wits.Gaussian.Wide

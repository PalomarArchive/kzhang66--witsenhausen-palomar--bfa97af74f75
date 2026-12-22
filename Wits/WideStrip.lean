/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideAreas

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

def band (g : Set ℝ) (e : ℝ → ℝ) (w c : ℝ) (q : ℝ × ℝ) :=
  q.1+c ∈ g ∧ |q.2-e (q.1+c)| ≤ w/2
def strip (F : ℝ × ℝ → ℝ) (g : Set ℝ) (e : ℝ → ℝ) (w c : ℝ) (q : ℝ × ℝ) :=
  {q | band g e w c q}.indicator (fun p => bell (p.1+c)*F (p.1+c,e (p.1+c))) q

theorem strip_meas (hf : Test F B) (hg : MeasurableSet g) (he : Measurable e) (w c : ℝ) :
    Measurable (strip F g e w c) := by
  have hu : Measurable (fun q : ℝ × ℝ => q.1+c) := measurable_fst.add_const _
  have hc : Measurable bell := by unfold bell gaussianPDFReal;fun_prop
  have hs : MeasurableSet {q | band g e w c q} :=
    (hu hg).inter (measurableSet_le (continuous_abs.measurable.comp (measurable_snd.sub (he.comp hu))) measurable_const)
  exact ((hc.comp hu).mul (hf.cont.measurable.comp (hu.prodMk (he.comp hu)))).indicator hs

theorem strip_bounds (hf : Test F B) (ht : 0 < t) (hu : t ≤ 1) (hw : w ≤ t)
    (hc : |c| ≤ t) (g : Set ℝ) (e : ℝ → ℝ) (q : ℝ × ℝ) :
    0 ≤ strip F g e w c q ∧ strip F g e w c q ≤ peak F t q := by
  unfold strip
  by_cases h : band g e w c q
  · rw [indicator_of_mem (show q ∈ {q | band g e w c q} from h)]
    exact ⟨mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hf.nn _),
      peak_ge hf ht (by simpa using hc) (by rw [abs_sub_comm];linarith [h.2])⟩
  rw [indicator_of_notMem (show q ∉ {q | band g e w c q} from h)]
  exact ⟨le_rfl,(peak_bounds hf (by rw [abs_of_pos ht]; exact hu) q).1⟩

theorem strip_int (hf : Test F B) (hg : MeasurableSet g) (he : Measurable e)
    (ht : 0 < t) (hu : t ≤ 1) (hw : w ≤ t) (hc : |c| ≤ t) :
    Integrable (strip F g e w c) plane := by
  apply (peak_int hf (show |t| ≤ 1 by rwa [abs_of_pos ht])).mono'
    (strip_meas hf hg he w c).aestronglyMeasurable
  filter_upwards with q
  obtain ⟨h1,h2⟩ := strip_bounds hf ht hu hw hc g e q
  rwa [Real.norm_eq_abs,abs_of_nonneg h1]
end Wits.Gaussian.Wide

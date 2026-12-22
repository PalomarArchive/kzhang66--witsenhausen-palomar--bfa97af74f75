/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpShuffle

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {ι : Type} {C : Finset ι} {a t : ι → ℝ} {w : ℝ → ℝ}

def exchangePay (G : ℝ → ℝ → ℝ) (s t : ℝ) :=
  ∫ u in loB s t, G u (u+t)+G (u+t) u

theorem block_pay {s r : ℝ} (hl : legal s r)
    (hw : ∀ u ∈ partB s r, w u = flipB s r u)
    {G : ℝ → ℝ → ℝ} (hi : Integrable (fun u => G u (w u)) U) :
    IntegrableOn (fun u => G u (u+r)+G (u+r) u) (loB s r) ∧
    (∫ u in partB s r, G u (w u) ∂U) = exchangePay G s r := by
  let f := fun u => G u (w u)
  have hi' : Integrable f (U.restrict (partB s r)) := hi.restrict
  rw [block_decomp hl] at hi'
  obtain ⟨h1,h2⟩ := integrable_add_measure.mp hi'
  have h3 : Integrable (fun u => f (u+r)) (volume.restrict (loB s r)) :=
    ((forwardB s r).integrable_comp h2.aestronglyMeasurable).mpr h2
  have he : (fun u => G u (u+r)+G (u+r) u) =ᵐ[volume.restrict (loB s r)]
      (fun u => f u+f (u+r)) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (loB s r) from measurableSet_Ico)]
      with u hu
    have hv : u+r ∈ hiB s r := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    dsimp only [f]
    rw [hw u (.inl hu),hw _ (.inr hv),flip_low hu,flip_high hv,add_neg_cancel_right]
  refine ⟨(h1.add h3).congr he.symm,?_⟩
  have emb : MeasurableEmbedding (fun x : ℝ => x+r) := (MeasurableEquiv.addRight r).measurableEmbedding
  change (∫ u in partB s r, f u ∂U) = _
  rw [block_decomp hl,integral_add_measure h1 h2,exchangePay,integral_congr_ae he,
    integral_add h1 h3,(forwardB s r).integral_comp emb f]

theorem exchange_formula (hl : ∀ i ∈ C, legal (a i) (t i))
    (hs : separate C a t) (hw : Shuffle C a t w) {G : ℝ → ℝ → ℝ}
    (gz : ∀ u, G u u = 0) (hi : Integrable (fun u => G u (w u)) U) :
    (∫ u, G u (w u) ∂U) = ∑ i ∈ C, exchangePay G (a i) (t i) := by
  have he : (fun u => G u (w u)) =
    fun u => ∑ i ∈ C, (partB (a i) (t i)).indicator (fun x => G x (w x)) u :=
    funext (shuffle_sum hs hw gz)
  apply Eq.trans (congrArg (fun f : ℝ → ℝ => ∫ u, f u ∂U) he)
  try dsimp only
  rw [integral_finsetSum _ (fun i _ => hi.indicator (measB (a i) (t i)))]
  exact Finset.sum_congr rfl fun i hi' =>
    (integral_indicator (measB (a i) (t i))).trans (block_pay (hl i hi') (hw.onB i hi') hi).2

end Wits.Gaussian.Sharp

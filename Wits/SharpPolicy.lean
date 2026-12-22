/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpSplit

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}
variable {ι : Type} {C : Finset ι} {a t : ι → ℝ} {w : ℝ → ℝ}

def relabel (p : Parameters) (w x : ℝ → ℝ) (y : ℝ) := x (quant p (w (rankP p y)))
theorem relabel_law (p : Parameters) (hw : MeasurePreserving w U U) (hT : Measurable T) :
    p.source.map (relabel p w T) = p.source.map T := by
  have hl := (quant_push p).comp (hw.comp (rank_push p))
  rw [← hl.map_eq] -- restore the original measure on the left
  rw [Measure.map_map hT hl.measurable,hl.map_eq]
  rfl
theorem relabel_valid (ht : T ∈ p.canonical) (hw : MeasurePreserving w U U) :
    Admissible p.source (relabel p w T) (p.fit T) ∧
    p.obs (relabel p w T) = p.obs T := by
  have hl := (quant_push p).comp (hw.comp (rank_push p))
  have hm : Measurable (relabel p w T) := ht.1.sig.comp hl.measurable
  have hi := (signal_moment p.source_moment.1 ht.1).1
  have hi' : Integrable (fun x => (relabel p w T x)^2) p.source :=
    (hl.integrable_comp hi.aestronglyMeasurable).mpr hi
  refine ⟨⟨hm,ht.1.recv,?_,?_⟩,congrArg density (relabel_law p hw ht.1.sig)⟩
  · apply ((hi'.fun_add p.source_moment.1).const_mul (2:ℝ)).mono'
      ((hm.fun_sub measurable_id).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simp only [id_eq,Pi.add_apply]
    nlinarith [sq_nonneg (relabel p w T x+x)]
  have hid : MeasurePreserving id noise noise := ⟨measurable_id,Measure.map_id⟩
  exact ((hl.prod hid).integrable_comp ht.1.est.aestronglyMeasurable).mpr ht.1.est

theorem relabel_read (p : Parameters) (w T : ℝ → ℝ) (hu : u ∈ unitI) :
    relabel p w T (quant p u) = T (quant p (w u)) := by rw [relabel,rank_quant p hu]

def table (p : Parameters) (T : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (u v : ℝ) :=
  F (quant p u) (T (quant p v))

theorem relabel_integral (hl : ∀ i ∈ C, legal (a i) (t i)) (hs : separate C a t)
    (hw : Shuffle C a t w) {F : ℝ → ℝ → ℝ}
    (hz : ∀ x, F x (T x) = 0)
    (hi : Integrable (fun x => F x (relabel p w T x)) p.source) :
    (∫ x, F x (relabel p w T x) ∂p.source) =
    ∑ i ∈ C, exchangePay (table p T F) (a i) (t i) := by
  have he : (fun u => F (quant p u) (relabel p w T (quant p u))) =ᵐ[U]
      (fun u => table p T F u (w u)) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet unitI from measurableSet_Ioo)] with u hu
    rw [relabel_read p w T hu,table]
  rw [(transfer_U hi).2,integral_congr_ae he]
  exact exchange_formula hl hs hw (fun u => hz (quant p u)) ((transfer_U hi).1.congr he)

end Wits.Gaussian.Sharp

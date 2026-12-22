/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CellLoss

@[expose] public section
/- The paper's action metric d_act is bounded by sqrt of the joint loss. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Gaussian.Parameters
open Search
set_option maxHeartbeats 900000
variable (p : Parameters)

def act (S h T d : ℝ → ℝ) :=
  max (Real.sqrt (∫ x, (S x-T x)^2 ∂p.source))
    (Real.sqrt (∫ w, (executed S h w-executed T d w)^2 ∂p.source.prod noise))

theorem act_le {S h T d : ℝ → ℝ} (ha : Admissible p.source S h)
    (ht : Admissible p.source T d) :
    p.act S h T d ≤ Real.sqrt (p.mse S h T d) := by
  have hi := p.loss2_int ha ht
  have hm := ha.sig
  have hu := ht.sig
  have hh := ha.recv
  have hd := ht.recv
  let f := fun w : ℝ × ℝ => (S w.1-T w.1)^2
  let g := fun w => (executed S h w-executed T d w)^2
  have hf : Integrable f (p.source.prod noise) := by
    refine hi.mono' ?_ (.of_forall fun w => ?_)
    · apply Measurable.aestronglyMeasurable; unfold f;fun_prop
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f w from sq_nonneg _)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hg : Integrable g (p.source.prod noise) := by
    refine hi.mono' ?_ (.of_forall fun w => ?_)
    · apply Measurable.aestronglyMeasurable; unfold g executed;fun_prop
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g w from sq_nonneg _)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have he : (∫ x, (S x-T x)^2 ∂p.source) = ∫ w, f w ∂p.source.prod noise := by
    rw [integral_prod _ hf]
    simp [f]
  rw [act,he]
  exact max_le (Real.sqrt_le_sqrt (integral_mono hf hi (fun _ => le_add_of_nonneg_right (sq_nonneg _))))
    (Real.sqrt_le_sqrt (integral_mono hg hi (fun _ => le_add_of_nonneg_left (sq_nonneg _))))

theorem action_cover {e : Data} (hf : e.F = p.F) {S h : Tables} {B : ℝ}
    (ha : p.ApproxTables e S h B) (b : ℕ) :
    ∃ q ≥ b, (retained e q).Finite ∧
      ∀ T d, Admissible p.source T d → p.cost T d = p.optimum →
        ∃ r ∈ retained e q, p.act (S q r) (h q r) T d < (1/2:ℝ)^b := by
  obtain ⟨q,hq,hf',hc⟩ := p.table_cover hf ha b
  refine ⟨q,hq,hf',?_⟩
  intro T d ht ho
  obtain ⟨r,hr,hm⟩ := hc T d ht ho
  have hx := ha.adm q r
  rw [via,via,hr.1] at hx
  exact ⟨r,hr,(p.act_le hx ht).trans_lt ((Real.sqrt_lt' (by positivity)).mpr hm)⟩
end Wits.Gaussian.Parameters

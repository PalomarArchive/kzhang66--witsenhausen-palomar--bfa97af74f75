/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffBasis

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable (H : Branch p a b) {M : Mesh a b n}

def pair (f g : ℝ → ℝ) := ∫ x in Icc a b, H.w x*f x*g x
theorem pair_int (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun x => H.w x*f x*g x) (Icc a b) :=
  ((H.wc.mul hf).mul hg).integrableOn_compact isCompact_Icc

theorem pair_zero (hf : ContinuousOn f (Icc a b)) (he : H.pair f f = 0) :
    EqOn f 0 (Icc a b) := by
  have hn : 0 ≤ᵐ[volume.restrict (Icc a b)] (fun x => H.w x*f x*f x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Pi.zero_apply,mul_assoc]
    exact mul_nonneg (H.wp hx).le (mul_self_nonneg _)
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hn (H.pair_int hf hf)).mp he
  have hc : Icc a b ⊆ closure (interior (Icc a b)) := by
    rw [interior_Icc,closure_Ioo H.ab.ne]
  have he' := Measure.eqOn_of_ae_eq h0 ((H.wc.mul hf).mul hf) continuousOn_const hc
  intro x hx
  have hz : H.w x*f x*f x = 0 := he' hx
  have hsimpa := hz

  simp only [mul_eq_zero,(H.wp hx).ne',false_or,or_self] at hsimpa
  exact hsimpa
theorem synth_pair (M : Mesh a b n) (q : Vec n) (hf : ContinuousOn f (Icc a b)) :
    H.pair f (synth M q) = ∑ j : Fin (n+1), q j*H.pair f (nodeTest M (M.edge j)) := by
  have hi (j : Fin (n+1)) (_ : j ∈ Finset.univ) : IntegrableOn
      (fun x => H.w x*f x*(q j*nodeTest M (M.edge j) x)) (Icc a b) :=
    H.pair_int hf (continuousOn_const.mul (M.line_cont _).continuousOn)
  unfold pair synth
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro j _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

def gram (M : Mesh a b n) : Vec n →ₗ[ℝ] Vec n where
  toFun q j := H.pair (synth M q) (nodeTest M (M.edge j))
  map_add' q v := by
    ext j
    simp only [Pi.add_apply,pair,synth_add,mul_add,add_mul]
    exact integral_add
      (H.pair_int (M.continuous (synth_affine M q)) (M.line_cont (tip (M.edge j))).continuousOn)
      (H.pair_int (M.continuous (synth_affine M v)) (M.line_cont (tip (M.edge j))).continuousOn)
  map_smul' c q := by
    ext j
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,pair,synth_scale]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring

theorem gram_surj (M : Mesh a b n) : Function.Surjective (H.gram M) := by
  apply LinearMap.surjective_of_injective
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro q hq
  have hq' : H.gram M q = 0 := hq
  have hc := M.continuous (synth_affine M q)
  have he : H.pair (synth M q) (synth M q) = 0 := by
    rw [H.synth_pair M q hc]
    apply Finset.sum_eq_zero
    intro j _
    exact mul_eq_zero_of_right _ (congrFun hq' j)
  have hz := H.pair_zero hc he
  change q = 0
  ext i
  exact (synth_node M q i).symm.trans (hz (M.node (Nat.le_of_lt_succ i.isLt)))
end Branch

end Wits.Gaussian.Spline.Off

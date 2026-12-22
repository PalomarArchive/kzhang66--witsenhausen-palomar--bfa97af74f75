/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ReceiverMesh

@[expose] public section
/- Eq. (C.2) on the true Gaussian channel. Tail and local regions are
   disjoint. Only the actual finite receiver needs measurability. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.Cutoff
open Grid Search Uniform
set_option maxHeartbeats 1100000

def W (m s z : ℝ) := 3*m+2*|z|+2*s+2
def tail (m s : ℝ) := {z : ℝ | m/2 < |z|}.indicator (fun z => W m s z ^ 2)
def precision (m s τ : ℝ) := τ/(20*(m+s+1))

theorem tail_integrable {m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) :
    Integrable (tail m s) noise := by
  apply Integrable.indicator _ (measurableSet_lt measurable_const (continuous_id.abs.measurable))
  apply (major_integrable (3*m+2*s+2)).mono' (by apply Measurable.aestronglyMeasurable; unfold W; fun_prop)
  refine .of_forall fun z => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply major_bound (by positivity)
  unfold W
  rw [abs_of_nonneg (by positivity)]
  linarith

theorem measurable_risk {d : ℝ → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hd : Measurable d) (hg : ∀ y, |d y| ≤ 2*|y|+B) (v : ℝ) :
    Integrable (fun z => (v-d (v+z))^2) noise := by
  refine (major_integrable (3*(|v|+1)+B)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    (.of_forall fun z => risk_envelope hb hg v v z (by simp))

theorem global_residual {m s v : ℝ} (hv : |v| ≤ m/2)
    {d : ℝ → ℝ} (hd : ∀ y, |d y| ≤ 2*|y|+2*s+1) (z : ℝ) :
    |v-d (v+z)| ≤ W m s z ∧
      (|z| ≤ m/2 → |v-d (v+z)| ≤ 5*m/2+2*s+1) := by
  have he := hd (v+z)
  have hh := abs_sub v (d (v+z))
  have hy := abs_add_le v z
  unfold W
  exact ⟨by linarith [abs_nonneg v],fun _ => by linarith⟩

theorem risk_diff {m s v τ : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) (ht : 0 ≤ τ)
    (hv : |v| ≤ m/2) {d g : ℝ → ℝ}
    (hd : ∀ y, |d y| ≤ 2*|y|+2*s+1) (hg : ∀ y, |g y| ≤ 2*|y|+2*s+1)
    (hc : ∀ y, |y| ≤ m → |d y-g y| ≤ 2*precision m s τ) (z : ℝ) :
    |(v-d (v+z))^2-(v-g (v+z))^2| ≤ τ + tail m s z := by
  obtain ⟨hd1,hd2⟩ := global_residual hv hd z
  obtain ⟨hg1,hg2⟩ := global_residual hv hg z
  by_cases h : m/2 < |z|
  · rw [tail,indicator_of_mem (show z ∈ {z : ℝ | m/2 < |z|} from h)]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hd1 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hg1 2
    rw [sq_abs] at h1 h2
    apply abs_sub_le_iff.mpr
    constructor <;> linarith [sq_nonneg (v-g (v+z)),sq_nonneg (v-d (v+z))]
  have hz := not_lt.mp h
  have hy := (abs_add_le v z).trans (by linarith : |v|+|z| ≤ m)
  have he := hc (v+z) hy
  have hh : |v-d (v+z)-(v-g (v+z))| ≤ 2*precision m s τ := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm];exact he
  rw [tail,indicator_of_notMem (show z ∉ {z : ℝ | m/2 < |z|} from h)]
  linarith only [residual hm hs ht rfl (hd2 hz) (hg2 hz) hh]

theorem gaussian_C2 {m s v τ : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) (ht : 0 ≤ τ)
    (hv : |v| ≤ m/2) {d g : ℝ → ℝ} (hdm : Measurable d) (hgm : Measurable g)
    (hd : ∀ y, |d y| ≤ 2*|y|+2*s+1) (hg : ∀ y, |g y| ≤ 2*|y|+2*s+1)
    (hc : ∀ y, |y| ≤ m → |d y-g y| ≤ 2*precision m s τ)
    (he : (∫ z, tail m s z ∂noise) ≤ τ) (K x : ℝ) :
    |row K (R d) x v - row K (R g) x v| ≤ 2*τ := by
  have hb : 0 ≤ 2*s+1 := by positivity
  have hi := measurable_risk hb hdm (fun y => by rw [← add_assoc];exact hd y) v
  have hj := measurable_risk hb hgm (fun y => by rw [← add_assoc];exact hg y) v
  rw [row,row,add_sub_add_left_eq_sub,R,R,show gaussianReal 0 1 = noise from rfl,← integral_sub hi hj]
  apply abs_integral_le_integral_abs.trans
  have hu := tail_integrable hm hs
  apply (integral_mono ((hi.sub hj).abs) ((integrable_const τ).add hu)
    (fun z => risk_diff hm hs ht hv hd hg hc z)).trans
  change (∫ z, τ + tail m s z ∂noise) ≤ 2*τ
  rw [integral_add (integrable_const _) hu,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  linarith
end Wits.Gaussian.Cutoff

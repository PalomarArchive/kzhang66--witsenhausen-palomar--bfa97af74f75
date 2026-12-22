/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageVolume

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Stage
open Parameters TableBound Transfer Wide
set_option maxHeartbeats 1050000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}
variable {c s l o α ρ β R₀ : ℝ}
open Real (exp log arctan)
variable {f g : ℝ → ℝ}
variable {δ : ℝ} {G : Set ℝ} {C : Finset ℝ}
open Central

def summands (C : Finset ℝ) (f g : ℝ → ℝ) (b x : ℝ) :=
  ∑ v ∈ C, cap b (f v+g v) v x

theorem envelope_sum (p : Parameters) (hl : Layout G f g α b δ)
    (hc : ∀ v ∈ C, v ∈ centers G f g δ) :
    (∑ v ∈ C, ∫ x in cell f g α b v, outer p b x) ≤ 1+2*b*p.maxDensity := by
  classical
  obtain ⟨hi,he⟩ := outer_int p hl.pos
  let F := fun v => (cell f g α b v).indicator (outer p b)
  have hj : ∀ v ∈ C, Integrable (F v) := fun _ _ => hi.indicator measurableSet_Ioc
  have hh : (∫ x, ∑ v ∈ C, F v x) ≤ ∫ x, outer p b x := by
    apply integral_mono (integrable_finsetSum C hj) hi
    intro x
    change (∑ v ∈ C, F v x) ≤ outer p b x
    by_cases h : ∃ v ∈ C, x ∈ cell f g α b v
    · obtain ⟨v,hv,hx⟩ := h
      rw [Finset.sum_eq_single_of_mem v hv]
      · exact le_of_eq (indicator_of_mem hx _)
      intro u hu hne
      exact indicator_of_notMem (fun hz =>
        disjoint_left.mp (disjoint_cells hl (hc u hu) (hc v hv) hne) hz hx) _
    push_neg at h
    rw [Finset.sum_eq_zero (fun v hv => indicator_of_notMem (h v hv) _)]
    exact outer_nn _ _ _
  rw [integral_finsetSum _ hj,he] at hh
  simpa only [F,cell,integral_indicator measurableSet_Ioc] using hh

theorem sum_cap (p : Parameters) (hl : Layout G f g α b δ)
    (hc : ∀ v ∈ C, v ∈ centers G f g δ) :
    Integrable (summands C f g b) p.source ∧
    (∫ x, summands C f g b x ∂p.source) ≤ b^2/6*(1+2*b*p.maxDensity) := by
  have hi : ∀ v ∈ C, Integrable (cap b (f v+g v) v) p.source := by
    intro v hv
    obtain ⟨hu,hv',_⟩ := hl.basic _ (hc v hv).1
    exact cap_int _ _ _ (add_nonneg hu hv')
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold summands
  rw [integral_finsetSum _ hi]
  apply le_trans _ (mul_le_mul_of_nonneg_left (envelope_sum p hl hc) (by positivity : 0 ≤ b^2/6))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v hv => cap_in_cell p hl (hc v hv).1

theorem pointwise (hl : Layout G f g α b δ) (hc : ∀ u, u ∈ C ↔ u ∈ centers G f g δ ∧ |u| ≤ M+b+δ)
    (hx : |x| ≤ M) (hp : 0 ≤ f v + g v) (hv : f v+g v < b^2/4 → v ∈ G) :
    b^2/4 - (b+δ+1)*δ - ((x-v)^2+(f v+g v)) ≤ summands C f g b x := by
  have hd := hl.fine
  have hb := hl.pos
  have h0 : 0 ≤ summands C f g b x := Finset.sum_nonneg fun _ _ => cap_nn _ _ _ _
  by_cases he : (x-v)^2+(f v+g v) < b^2/4
  · obtain ⟨z,hz,hz',hf⟩ := rep hl (hv (by nlinarith))
    have hy := cap_bound hb hp (lt_max_of_lt_left
      (by linarith : 0 < b^2/4-(f v+g v)-(x-v)^2))
    have hj := abs_sub_le x v z
    rw [abs_sub_comm v z] at hj
    have hk := abs_sub_le z x 0
    rw [sub_zero,sub_zero,abs_sub_comm z x] at hk
    have hm : z ∈ C := (hc z).mpr ⟨hz,by linarith⟩
    apply le_trans _ (Finset.single_le_sum (f := fun u => cap b (f u+g u) u x)
      (fun _ _ => cap_nn _ _ _ _) hm)
    apply le_trans _ (le_max_left _ _)
    have h1 : (x-z)^2 ≤ (|x-v|+δ)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    linarith [sq_abs (x-v),mul_le_mul_of_nonneg_right hy.le hd.le]
  exact le_trans (by linarith [mul_pos (by positivity : 0 < b+δ+1) hd]) h0

end Wits.Gaussian.Stage

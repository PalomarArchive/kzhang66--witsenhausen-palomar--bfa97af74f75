/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CurveMesh

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Mesh
variable (M : Mesh a b n)

def ramp (i : ℕ) (x : ℝ) := min 1 (max 0 ((x-M.edge i)/M.width i))
def line (f : ℝ → ℝ) (x : ℝ) := f a +
  ∑ i ∈ Finset.range n, (f (M.edge (i+1))-f (M.edge i))*M.ramp i x
theorem line_cont (f : ℝ → ℝ) : Continuous (M.line f) := by unfold line ramp;fun_prop

theorem line_cell (f : ℝ → ℝ) (hi : i < n) (ht : t ∈ Icc (0:ℝ) 1) :
    M.line f (blend (M.edge i) (M.edge (i+1)) t) =
      blend (f (M.edge i)) (f (M.edge (i+1))) t := by
  let x := blend (M.edge i) (M.edge (i+1)) t
  let d := fun j => f (M.edge (j+1))-f (M.edge j)
  have hx : x ∈ M.cell i := M.blend_mem hi ht
  have hp := M.positive hi
  have h1 : M.ramp i x = t := by
    have he : x-M.edge i = t*M.width i := by unfold x blend width;ring
    rw [ramp,he,mul_div_cancel_right₀ _ hp.ne',max_eq_right ht.1,min_eq_right ht.2]
  have h2 : (∑ k ∈ Finset.range n, d k * M.ramp k x) =
      ∑ k ∈ Finset.range (i+1), d k * M.ramp k x := by
    symm
    apply Finset.sum_subset (Finset.range_mono (show i+1 ≤ n from hi))
    intro j hj hj'
    have he : i+1 ≤ j := le_of_not_gt (mt Finset.mem_range.mpr hj')
    have hp' := M.positive (Finset.mem_range.mp hj)
    have hx' : x ≤ M.edge j := hx.2.trans (M.ordered he (Finset.mem_range.mp hj).le)
    rw [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx') hp'.le),
      min_eq_right zero_le_one,mul_zero]
  have h3 : (∑ k ∈ Finset.range i, d k * M.ramp k x) = f (M.edge i)-f (M.edge 0) := by
    rw [← Finset.sum_range_sub (fun k => f (M.edge k))]
    apply Finset.sum_congr rfl
    intro j hj
    have hji := Finset.mem_range.mp hj
    have hx' : M.edge (j+1) ≤ x := (M.ordered hji hi.le).trans hx.1
    have hh : 1 ≤ (x-M.edge j)/M.width j := (one_le_div (M.positive (hji.trans hi))).mpr
      (sub_le_sub_right hx' _)
    rw [ramp,min_eq_left (hh.trans (le_max_right _ _)),mul_one]
  change f a + (∑ k ∈ Finset.range n, d k * M.ramp k x) = _
  rw [h2,Finset.sum_range_succ,h3,h1,M.left]
  unfold d blend
  ring

theorem line_node (f : ℝ → ℝ) (hi : i ≤ n) : M.line f (M.edge i) = f (M.edge i) := by
  rcases hi.eq_or_lt with rfl|h
  · have hh := M.line_cell f (i := i-1) (by have := M.hn;omega)
      (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    simpa [blend,Nat.sub_add_cancel M.hn] using hh
  simpa [blend] using M.line_cell f h (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
theorem line_affine (f : ℝ → ℝ) : M.affine (M.line f) := by
  intro i hi t ht
  rw [M.line_cell f hi ht,M.line_node f hi.le,M.line_node f hi]
theorem line_eq (hp : M.affine P) (hx : x ∈ Icc a b) : M.line P x = P x := by
  obtain ⟨i,hi,hx⟩ := M.cover hx
  obtain ⟨t,ht,rfl⟩ := M.coordinate hi hx
  exact (M.line_cell P hi ht).trans (hp _ hi _ ht).symm
theorem continuous (hp : M.affine P) : ContinuousOn P (Icc a b) :=
  (M.line_cont P).continuousOn.congr (fun _ hx => (M.line_eq hp hx).symm)
end Mesh

end Wits.Gaussian.Spline

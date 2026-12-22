/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffModel

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
abbrev Vec (n : ℕ) := Fin (n+1) → ℝ
variable (M : Mesh a b n)
def synth (q : Vec n) (x : ℝ) :=
  ∑ i : Fin (n+1), q i*nodeTest M (M.edge i) x
def sample (P : ℝ → ℝ) : Vec n := fun i => P (M.edge i)

theorem synth_affine (q : Vec n) : M.affine (synth M q) := by
  intro j hj t ht
  unfold synth
  have hv (i : Fin (n+1)) := M.line_affine (tip (M.edge i)) j hj t ht
  unfold nodeTest blend
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold blend at hv
  rw [hv i]
  ring

theorem edge_inj {i j : Fin (n+1)} (h : M.edge i = M.edge j) : i = j := by
  have he (k l : Fin (n+1)) (hkl : k.val < l.val) : M.edge k.val < M.edge l.val :=
    (M.inc _ (by omega)).trans_le (M.ordered hkl (by omega))
  rcases lt_trichotomy i.val j.val with hi|hi|hi
  · exact (ne_of_lt (he i j hi) h).elim
  · exact Fin.ext hi
  · exact (ne_of_lt (he j i hi) h.symm).elim

theorem synth_node (q : Vec n) (i : Fin (n+1)) : synth M q (M.edge i) = q i := by
  have he : ∀ j : Fin (n+1), nodeTest M (M.edge j) (M.edge i) = if i=j then 1 else 0 := by
    intro j
    rw [nodeTest,M.line_node _ (Nat.le_of_lt_succ i.isLt),tip]
    simp only [show M.edge i = M.edge j ↔ i = j from
      ⟨edge_inj M,fun h => congrArg (fun k : Fin (n+1) => M.edge k) h⟩]
  simp [synth,he]

theorem synth_repr (hp : M.affine P) :
    EqOn (synth M (sample M P)) P (Icc a b) := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := M.cover hx
  obtain ⟨t,ht,rfl⟩ := M.coordinate hi hx
  rw [synth_affine M _ i hi t ht,hp i hi t ht,
      show synth M (sample M P) (M.edge i) = P (M.edge i) from
        synth_node M _ ⟨i,by omega⟩,
      show synth M (sample M P) (M.edge (i+1)) = P (M.edge (i+1)) from
        synth_node M _ ⟨i+1,by omega⟩]

theorem synth_add (q v : Vec n) (x : ℝ) : synth M (q+v) x = synth M q x + synth M v x := by
  simp only [synth,Pi.add_apply,add_mul,Finset.sum_add_distrib]
theorem synth_scale (c : ℝ) (q : Vec n) (x : ℝ) : synth M (c • q) x = c*synth M q x := by
  simp only [synth,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
end Branch

end Wits.Gaussian.Spline.Off

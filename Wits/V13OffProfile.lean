/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffScale

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

def bend (H : Branch p a b) (x : ℝ) := H.q x/H.ρ x^2
def shift (H : Branch p a b) (n : ℕ) (P : ℝ → ℝ) (x : ℝ) :=
  (n:ℝ)^2*(H.T x-P x) - H.bias x

theorem corrected_eq (H : Branch p a b) (M : Mesh a b n) (i : ℕ) (z : ℝ) :
    let t := z+1/2
    let l := M.edge i
    let u := M.edge (i+1)
    H.corrected M i z =
      ((n:ℝ)^2*H.jet l (M.atZ i z) - t*((n:ℝ)^2*H.jet l u)) +
      (((n:ℝ)*M.width i)^2 * ((t^2-t)*H.q l/2)) + blend (H.bias l) (H.bias u) t := by
  unfold corrected blend jet Mesh.atZ Mesh.width
  ring

theorem corrected_cont (H : Branch p a b) (M : Mesh a b n) (hi : i < n) :
    ContinuousOn (H.corrected M i) zone := by
  have hh := pull M hi H.cont
  unfold corrected blend
  dsimp only
  refine ContinuousOn.add (continuousOn_const.mul (hh.sub ?_)) ?_ <;> fun_prop

theorem split_scaled (H : Branch p a b) {M : Mesh a b n} (hp : M.affine P)
    (hi : i < n) (hz : z ∈ zone) :
    (n:ℝ)^2*(H.T (M.atZ i z)-P (M.atZ i z)) = H.corrected M i z +
     blend (H.shift n P (M.edge i)) (H.shift n P (M.edge (i+1))) (z+1/2) := by
  have ht : z+1/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  unfold shift corrected
  rw [M.z_eq,hp i hi _ ht]
  unfold blend;ring

namespace Zoom
variable (Z : H.Zoom M r x)
include Z
theorem shape (hz : ∀ n, X n ∈ zone) (ht : Tendsto X atTop (𝓝 z)) :
    Tendsto (fun n => H.corrected (M n) (r n) (X n)) atTop (𝓝 (res 1 (H.bend x) z)) := by
  have ht' := ht.add_const (1/2:ℝ)
  have h1 := Z.small_jet (X := fun n => (M n).atZ (r n) (X n))
    (fun n => (M n).z_mem (Z.index n) (hz n))
  have h2 := Z.small_jet (X := fun n => (M n).edge (r n+1))
    (fun n => right_mem_Icc.mpr ((M n).inc _ (Z.index n)).le)
  have h3 := (Z.scale.pow 2).mul ((((ht'.pow 2).sub ht').mul (Z.left H.qc)).div_const 2)
  have h4 := ((ht'.const_sub 1).mul (Z.left H.bc)).add (ht'.mul (Z.right H.bc))
  have he := ((h1.sub (ht'.mul h2)).add h3).add h4
  simp_rw [corrected_eq]
  convert he using 2
  · rfl
  unfold res bend bias
  ring
end Zoom
end Branch

end Wits.Gaussian.Spline.Off

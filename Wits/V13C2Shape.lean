/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13C2Data

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

open Branch
variable {D : Branch p a b}
namespace Probe
variable {H : Probe D} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

def bend (H : Probe D) (x : ℝ) := H.q x/D.ρ x^2
def shift (H : Probe D) (n : ℕ) (P : ℝ → ℝ) (x : ℝ) :=
  (n:ℝ)^2*(H.T x-P x) - H.bias x

def corrected (H : Probe D) (M : Mesh a b n) (i : ℕ) (z : ℝ) :=
  let l := M.edge i
  let u := M.edge (i+1)
  let t := z+1/2
  (n:ℝ)^2*(H.T (M.atZ i z)-blend (H.T l) (H.T u) t) + blend (H.bias l) (H.bias u) t

theorem corrected_cont (H : Probe D) (M : Mesh a b n) (hi : i < n) :
    ContinuousOn (H.corrected M i) zone := by
  have hh := pull M hi H.cont
  unfold corrected blend
  dsimp only
  refine ContinuousOn.add (continuousOn_const.mul (hh.sub ?_)) ?_ <;> fun_prop

theorem split_scaled (H : Probe D) {M : Mesh a b n} (hp : M.affine P)
    (hi : i < n) (hz : z ∈ zone) :
    (n:ℝ)^2*(H.T (M.atZ i z)-P (M.atZ i z)) = H.corrected M i z +
     blend (H.shift n P (M.edge i)) (H.shift n P (M.edge (i+1))) (z+1/2) := by
  have ht : z+1/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  unfold shift corrected
  rw [M.z_eq,hp i hi _ ht]
  unfold blend;ring


theorem shape {H : Probe D} (Z : D.Zoom M r x)
    (hz : ∀ n, X n ∈ zone) (ht : Tendsto X atTop (𝓝 z)) :
    Tendsto (fun n => H.corrected (M n) (r n) (X n)) atTop (𝓝 (res 1 (H.bend x) z)) := by
  apply (Z.prof_limit H.smooth hz ht).congr'
  filter_upwards with n
  have hu : X n+1/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [(hz n).1],by linarith [(hz n).2]⟩
  unfold profile corrected
  dsimp only
  rw [(M n).z_eq,(M n).line_cell _ (Z.index n) hu,(M n).line_cell _ (Z.index n) hu]
  rfl

end Probe
end Wits.Gaussian.Spline.Off

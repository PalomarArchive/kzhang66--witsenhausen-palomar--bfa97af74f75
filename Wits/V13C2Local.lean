/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13C2Gram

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

def change (H : Probe D) (M : Mesh a b n) (i : ℕ) (s : Bool) :=
  (H.defect M i s*entry D M i (!s) (!s) -
    H.defect M i (!s)*entry D M i s (!s)) / determinant D M i

def deviation (H : Probe D) (M : Mesh a b n) (i : ℕ) (z : ℝ) :=
  H.corrected M i z -
    (H.change M i false * side false z + H.change M i true * side true z)

def value (H : Probe D) (M : Mesh a b n) (i : ℕ) (s : Bool) :=
  let x := M.edge (if s then i+1 else i)
  H.T x + (H.change M i s-H.bias x)/(n:ℝ)^2

def separate (H : Probe D) (M : Mesh a b n) (i : ℕ) (z : ℝ) :=
  H.value M i false*side false z + H.value M i true*side true z

theorem deviation_eq (H : Probe D) (M : Mesh a b n) (i : ℕ) (z : ℝ) :
    (n:ℝ)^2*(H.T (M.atZ i z)-H.separate M i z) = H.deviation M i z := by
  have := M.hn
  simp only [separate,value,side,hat,Bool.false_eq_true,↓reduceIte,deviation,corrected,blend]
  field_simp
  ring

theorem system (H : Probe D) (M : Mesh a b n) (i : ℕ) (hd : 0 < determinant D M i) (s : Bool) :
    H.defect M i s =
      H.change M i false * entry D M i s false + H.change M i true * entry D M i s true := by
  unfold change
  cases s <;> simp only [Bool.not_true,Bool.not_false] <;> field_simp <;> unfold determinant <;> ring

theorem orth_deviation (H : Probe D) (M : Mesh a b n) (hi : i < n)
    (hd : 0 < determinant D M i) (s : Bool) :
    avg (fun z => D.w (M.atZ i z)*(H.deviation M i z * side s z)) = 0 := by
  have hh := H.system M i hd s
  have hi0 := (zone_ii (entry_cont (D := D) (M := M) hi s false)).const_mul (H.change M i false)
  have hi1 := (zone_ii (entry_cont (D := D) (M := M) hi s true)).const_mul (H.change M i true)
  rw [← sub_eq_zero,defect,entry,entry,avg,avg,avg,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hi0 hi1,
    ←intervalIntegral.integral_sub (zone_ii (H.defect_cont M hi s)) (hi0.add hi1)] at hh
  rw [←hh,avg]
  apply intervalIntegral.integral_congr
  intro z _
  unfold deviation
  ring

theorem local_normal (H : Probe D) (M : Mesh a b n) (hi : i < n)
    (hd : 0 < determinant D M i) (s : Bool) :
    avg (fun z => D.w (M.atZ i z)*((H.T (M.atZ i z)-H.separate M i z)*side s z)) = 0 := by
  have := M.hn
  apply (mul_eq_zero.mp (show (n:ℝ)^2*avg (fun z =>
    D.w (M.atZ i z)*((H.T (M.atZ i z)-H.separate M i z)*side s z)) = 0 from ?_)).resolve_left (by positivity)
  rw [←H.orth_deviation M hi hd s,avg,avg,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  rw [←H.deviation_eq]
  ring
end Probe
end Wits.Gaussian.Spline.Off

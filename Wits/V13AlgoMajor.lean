/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoFactors

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

def majorX (a : Plant) (d : Formula) : ℚ :=
  (2*(Oracle.size a.k)^2+34)*(2*d.1^2)+2*(Oracle.size a.k)^2

def major0 (a : Plant) (d : Formula) : ℚ :=
  (2*(Oracle.size a.k)^2+34)*(2*d.2^2)+4*(stageLimit a)^2

noncomputable def boundPair (a : Plant) (d : Formula) (x z : ℝ) :=
  (majorX a d:ℝ)*x^2 + 32*z^2 + (major0 a d:ℝ)

theorem pair_bound_abstract {x z t v k u b r l : ℝ} (hs : t = r*x+l)
    (hv : |v| ≤ 2*|t+z|+b) (hk : k^2 ≤ u^2) :
    k^2*(t-x)^2 + (t-v)^2 ≤
      ((2*u^2+34)*(2*r^2)+2*u^2)*x^2+32*z^2+((2*u^2+34)*(2*l^2)+4*b^2) := by
  have ht : t^2 ≤ 2*r^2*x^2+2*l^2 := by
    rw [hs]
    nlinarith only [sq_nonneg (r*x-l)]
  have hq : v^2 ≤ 16*t^2+16*z^2+2*b^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at h
    have hh := sq_nonneg (2*|t+z|-b)
    have hi : (2*|t+z|+b)^2 ≤ 8*(t+z)^2+2*b^2 := by
      nlinarith only [hh,sq_abs (t+z)]
    nlinarith only [h,hi,sq_nonneg (t-z)]
  have he : (t-x)^2 ≤ 2*t^2+2*x^2 := by nlinarith only [sq_nonneg (t+x)]
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (t-x)),
    mul_le_mul_of_nonneg_left he (sq_nonneg u),hq,sq_nonneg (t+v),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*u^2+34 by positivity)]

theorem pair_bound (h : Matches a p) (q : ℕ) (d : Formula) (x z : ℝ) :
    actualPair p ((output h).U q) d x z ≤ boundPair a d x z := by
  unfold actualPair boundPair majorX major0
  push_cast
  apply pair_bound_abstract rfl (fit_size h q _)
  exact pow_le_pow_left₀ p.hk.le ((le_abs_self _).trans h.k.bound) 2

def majorBand (a : Plant) (d : Formula) (X Z : Band) :=
  ((X.square.scale (majorX a d)).add (Z.square.scale 32)).add (Band.fixed (major0 a d))

theorem major_tracks (a : Plant) (d : Formula) (x z : ℝ) :
    Tracks (fun n => majorBand a d (cellBox x n) (cellBox z n)) (boundPair a d x z) := by
  have ht := (((box_tracks x).square.scale (majorX a d)).add
    ((box_tracks z).square.scale 32)).add (fixed_ok (major0 a d))
  have hsimpa := ht

  simp only [Rat.cast_ofNat] at hsimpa
  exact hsimpa
end Wits.Gaussian.V13.Knots.Algo

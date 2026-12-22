/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndModulus

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}
open Knots Knots.Algo Oracle
variable {a : Plant} {q : ℕ} {x y u v l r M z : ℝ} {A B : ℝ → ℝ}
open TableBound
variable {L : ℚ} {x' y' u' v' : ℝ}

theorem over_unit {f : ℝ → ℝ} (hh : ∀ z ∈ Icc (0:ℝ) 1, |f z| ≤ M) :
    |∫ z in (0:ℝ)..1, f z| ≤ M := by
  have ht : ∀ z ∈ uIoc (0:ℝ) 1, ‖f z‖ ≤ M := by
    intro z hz
    rw [uIoc_of_le zero_le_one] at hz
    exact (Real.norm_eq_abs _).trans_le (hh z ⟨hz.1.le,hz.2⟩)
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const ht

noncomputable def average (p : Parameters) (A : ℝ → ℝ) (x y u v : ℝ) :=
  ∫ z in (0:ℝ)..1, fee p A (mix x y z) (mix u v z)

theorem average_eq : segment p A x y u v = (y-x)*average p A x y u v := by
  unfold segment average fee
  simp_rw [←mix_alt u v]
  rfl

def localLip (a : Plant) (L : ℚ) :=
  2*market a L + (2*L)*feeSlope a L

theorem localLip_pos (a : Plant) (hL : 0 ≤ L) : 0 < localLip a L := by
  have hl := peak_pos a
  have hu := billTop_pos a L
  have hf := feeSlope_pos a hL
  unfold localLip market
  positivity

theorem segment_lip (h : Matches a p) (q : ℕ)
    (hx : |x| ≤ L) (hy : |y| ≤ L) (hu : |u| ≤ L) (hv : |v| ≤ L)
    (hx' : |x'| ≤ L) (hy' : |y'| ≤ L) (hu' : |u'| ≤ L) (hv' : |v'| ≤ L)
    (h₁ : |x-x'| ≤ δ) (h₂ : |y-y'| ≤ δ) (h₃ : |u-u'| ≤ δ) (h₄ : |v-v'| ≤ δ) :
    |segment p ((output h).U q) x y u v - segment p ((output h).U q) x' y' u' v'| ≤
      (localLip a L:ℝ)*δ := by
  let T := (output h).U q
  have hb : |average p T x y u v| ≤ market a L :=
    over_unit (fun _ hz => fee_bound h q (mix_in hx hy hz) (mix_in hu hv hz))
  have hh : |average p T x y u v - average p T x' y' u' v'| ≤ (feeSlope a L:ℝ)*δ := by
    rw [average,average,← intervalIntegral.integral_sub
      ((fee_cont h q x y u v).intervalIntegrable _ _) ((fee_cont h q x' y' u' v').intervalIntegrable _ _)]
    exact over_unit fun _ hz => fee_lip h q (mix_in hx hy hz) (mix_in hx' hy' hz)
      (mix_in hu hv hz) (mix_in hu' hv' hz) (mix_close h₁ h₂ hz) (mix_close h₃ h₄ hz)
  have hd : |(y-x)-(y'-x')| ≤ 2*δ := by
    rw [show (y-x)-(y'-x') = (y-y')-(x-x') by ring]
    linarith only [abs_sub (y-y') (x-x'),h₁,h₂]
  have hf : |y'-x'| ≤ 2*(L:ℝ) := by linarith only [abs_sub y' x',hx',hy']
  rw [average_eq,average_eq]
  apply (product_control hd hh hf hb).trans
  rw [localLip]
  push_cast
  exact le_of_eq (by ring)

end Wits.Gaussian.V13.Design.Mesh

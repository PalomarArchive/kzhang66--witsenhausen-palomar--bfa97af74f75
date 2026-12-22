/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SecondGrid
public import Wits.CentralFirst

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Second
open Parameters
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
open Central Trace

def rate (n : ℕ) := (n:ℝ)*162/100000000000000000

theorem paid {a b m : ℕ} {x y q r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : (a:ℝ)/1000000000 ≤ q) (hb : (b:ℝ)/1000000000 ≤ r)
    (h : 0.0162*((m:ℝ)/100)^2 ≤ x+y) :
    rate (min a b * m^2) ≤ q*x+r*y := by
  have hm : (min a b:ℕ) ≤ a := min_le_left _ _
  have hn : (min a b:ℕ) ≤ b := min_le_right _ _
  have hu := mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr hm) (by norm_num : (0:ℝ) ≤ 1000000000)).trans ha) hx
  have hv := mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr hn) (by norm_num : (0:ℝ) ≤ 1000000000)).trans hb) hy
  unfold rate
  rw [Nat.cast_mul,Nat.cast_pow]
  linarith only [hu,hv,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (min a b))]

theorem packing {a b c d s : ℕ} {x y z w q r u v : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (ha : (a:ℝ)/1000000000 ≤ q) (hb : (b:ℝ)/1000000000 ≤ r)
    (hc : (c:ℝ)/1000000000 ≤ u) (hd : (d:ℝ)/1000000000 ≤ v)
    (h : 0.0162*6^2 ≤ x+y) (h' : 0.0162*6^2 ≤ z+w)
    (g : 0.0162*((s:ℝ)/100)^2 ≤ x+z) :
    rate (allot a b c d s) ≤ (q*x+r*y)+(u*z+v*w) := by
  let m := min a b
  let n := min c d
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)
  have h2 := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) n)
  have h3 := paid (a := a-m) (b := c-n) hx hz (q := q-(m:ℝ)/1000000000)
    (r := u-(n:ℝ)/1000000000)
    (by rw [Nat.cast_sub (min_le_left a b),sub_div]; linarith)
    (by rw [Nat.cast_sub (min_le_left c d),sub_div]; linarith) g
  have hy' := mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (min_le_right a b)) (by norm_num : (0:ℝ) ≤ 1000000000)).trans hb) hy
  have hw' := mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (min_le_right c d)) (by norm_num : (0:ℝ) ≤ 1000000000)).trans hd) hw
  unfold rate allot
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  unfold rate at h3
  dsimp only [m,n] at h1 h2 h3
  linarith only [h1,h2,h3,hy',hw']

end Wits.Gaussian.Second

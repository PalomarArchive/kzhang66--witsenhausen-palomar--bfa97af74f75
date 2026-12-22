/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RationalReceiver

@[expose] public section
/- Given a passing m, both mesh widths are computed by finite rational
   operations. The state grid reuses the second cutoff test. -/
namespace Wits.Gaussian.Quad
open Search Grid Cutoff Parameters
set_option maxHeartbeats 1350000

def qPrecision (σ : ℚ) (q m : ℕ) := tolerance q / (20*((m:ℚ)+(σ+1)+1))
def qB (σ : ℚ) (m N : ℕ) :=
  1+(4*3^⌈sExp σ⌉₊ : ℚ)*N*((N:ℚ)+1)^2*2^(5*m^2)
def qFloor (σ : ℚ) (m : ℕ) := lowerExp ((m:ℚ)^2+4*(σ+1)^2)/4
def qL (σ : ℚ) (m N : ℕ) :=
  2+(qB σ m N+((m:ℚ)+2*(σ+1))*(qB σ m N+2*m))/qFloor σ m
def obsCount (σ : ℚ) (q m : ℕ) := m+⌈qL σ m (100*m^2)/qPrecision σ q m⌉₊
def stateCount (m : ℕ) := m+2^(100*m^2)

theorem qPrecision_pos {σ : ℚ} (hs : 0 < σ) (q m : ℕ) : 0 < qPrecision σ q m :=
  div_pos (tolerance_pos q) (by positivity)

theorem qPrecision_eq (σ : ℚ) (q m : ℕ) :
    (qPrecision σ q m:ℝ) = precision m ((σ:ℝ)+1) (tau q) := by
  unfold qPrecision precision
  push_cast
  rw [tolerance_cast]

theorem qB_bound (σ : ℚ) (m N : ℕ) : B σ m N ≤ (qB σ m N:ℝ) := by
  have hs := exponential_upper (x := (sExp σ:ℝ)) (n := ⌈sExp σ⌉₊) (by exact_mod_cast Nat.le_ceil _)
  simp only [sExp,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow] at hs
  unfold B qB scale
  push_cast
  gcongr
  exact hs

theorem qFloor_bound (σ : ℚ) (m : ℕ) :
    0 < (qFloor σ m:ℝ) ∧ (qFloor σ m:ℝ) ≤ floorP σ m := by
  have h := lowerExp_bound ((m:ℚ)^2+4*(σ+1)^2)
  have h' := lowerExp_pos ((m:ℚ)^2+4*(σ+1)^2)
  rw [qFloor,Rat.cast_div,Rat.cast_ofNat]
  refine ⟨by positivity,?_⟩
  rw [floorP,show -(m:ℝ)^2-4*((σ:ℝ)+1)^2 = -((m:ℝ)^2+4*((σ:ℝ)+1)^2) by ring]
  push_cast at h
  linarith

theorem qL_bound {σ : ℚ} (hs : 0 < σ) (m N : ℕ) : meshL σ m N ≤ (qL σ m N:ℝ) := by
  have hl := qFloor_bound σ m
  have h1 := hl.1
  have h2 := floor_pos σ m
  have hb := qB_bound σ m N
  have hh : 0 ≤ B σ m N := by have := scale_pos σ;unfold B;positivity
  unfold meshL qL
  push_cast
  apply add_le_add le_rfl
  apply (div_le_div_of_nonneg_right _ h2.le).trans
    (div_le_div_of_nonneg_left (by have := hh.trans hb; positivity) h1 hl.2)
  gcongr

theorem obs_mesh {σ : ℚ} (hs : 0 < σ) (q m : ℕ) :
    meshL σ m (gridN m)*mesh (obsCount σ q m) ≤ precision m ((σ:ℝ)+1) (tau q) := by
  have h1 := qPrecision_pos hs q m
  have h2 : qL σ m (gridN m) / qPrecision σ q m ≤ (obsCount σ q m:ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have h3 : (qL σ m (gridN m):ℝ) ≤ (obsCount σ q m:ℝ)*(qPrecision σ q m:ℝ) := by
    exact_mod_cast (div_le_iff₀ h1).mp h2
  rw [mesh,← qPrecision_eq,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith [qL_bound hs m (gridN m),show 0 < (qPrecision σ q m:ℝ) by positivity]

theorem state_mesh (p : Parameters) {q m : ℕ} (hc : p.Checks q m) :
    p.modulus m * mesh (stateCount m) ≤ tau q := by
  have hm := (p.from_checks hc).1
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu : mesh (stateCount m) ≤ (1/2:ℝ)^(gridN m) := by
    rw [mesh,one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    have h : 2^(gridN m) ≤ stateCount m := Nat.le_add_left _ _
    exact (show (2:ℝ)^(gridN m) ≤ (stateCount m:ℝ) by exact_mod_cast h).trans (by linarith)
  have h0 := zero_le_one.trans (p.modulus_one m)
  exact (mul_le_mul (le_mul_of_one_le_right h0 hm') hu
    (by unfold mesh;positivity) (by positivity)).trans hc.rounding
end Wits.Gaussian.Quad

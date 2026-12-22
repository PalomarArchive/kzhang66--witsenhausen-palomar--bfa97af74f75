/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ScaledPolynomials

@[expose] public section
/- Executable evaluation of the continuous polynomial receiver at a
   rational point. The error tolerance is an arbitrary positive rational. -/
namespace Wits.Gaussian.Quad
open Search Grid Cutoff Uniform
set_option maxHeartbeats 1450000

def qDen (σ : ℚ) (N : ℕ) (s : Bits) (y δ : ℚ) :=
  max (expQ (sExp σ) δ/4 + qP N s y) (expQ (bExp σ y) δ/16)
def cap (σ y : ℚ) := |y|+2*(σ+1)
def floorQ (σ y : ℚ) := lowerExp (bExp σ y)/16
def target (σ y ε : ℚ) := ε * floorQ σ y / (1 + cap σ y)
def pointQ (σ : ℚ) (N : ℕ) (s : Bits) (y ε : ℚ) :=
  let a := cap σ y
  max (-a) (min a (qD N s y / qDen σ N s y (target σ y ε))) + y

theorem qDen_ok (σ : ℚ) (N : ℕ) (s : Bits) (y : ℚ) {δ : ℚ} (hd : 0 < δ) :
    (floorQ σ y:ℝ) ≤ denom σ N s y ∧
    denom σ N s y ≤ (qDen σ N s y δ:ℝ) ∧
    |(qDen σ N s y δ:ℝ)-denom σ N s y| ≤ δ := by
  have ha := expQ_error (show 0 ≤ sExp σ by unfold sExp;positivity) hd
  have hb := expQ_error (show 0 ≤ bExp σ y by unfold bExp sExp;positivity) hd
  have hc : 0 < (δ:ℝ) := by exact_mod_cast hd
  unfold qDen denom floorQ
  simp only [Rat.cast_max,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
  refine ⟨le_max_of_le_right (div_le_div_of_nonneg_right (lowerExp_bound _) (by norm_num)),
    max_le_max (by linarith [ha.1]) (by linarith [hb.1]),?_⟩
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  apply max_le <;> apply abs_le.mpr
  · constructor <;> linarith [ha.1,ha.2]
  constructor <;> linarith [hb.1,hb.2]

theorem pointQ_ok {σ ε : ℚ} (hs : 0 < σ) (he : 0 < ε) (N : ℕ) (s : Bits) (y : ℚ) :
    |(pointQ σ N s y ε:ℝ) - approx σ N s y| ≤ ε := by
  have ha : 0 < cap σ y := by unfold cap;positivity
  have hl : 0 < floorQ σ y := div_pos (lowerExp_pos _) (by norm_num)
  have hd : 0 < target σ y ε := by unfold target;positivity
  obtain ⟨h1,h2,h3⟩ := qDen_ok σ N s y hd
  have hl' : 0 < (floorQ σ y:ℝ) := by exact_mod_cast hl
  have ha' : 0 < (cap σ y:ℝ) := by exact_mod_cast ha
  have hd' : 0 < (target σ y ε:ℝ) := by exact_mod_cast hd
  have hc : (cap σ y:ℝ) = |(y:ℝ)|+2*((σ:ℝ)+1) := by simp [cap]
  rw [fraction_scaled,← hc]
  unfold pointQ
  simp only [Rat.cast_add,Rat.cast_max,Rat.cast_min,Rat.cast_div,Rat.cast_neg]
  rw [add_comm _ (y:ℝ),add_sub_add_left_eq_sub]
  refine (truncation_error ha'.le hl' (h1.trans h2) h1 h3
    (show |(qD N s y:ℝ)-qD N s y| ≤ (target σ y ε:ℝ) by simpa using hd'.le)).trans ?_
  rw [target,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_mul]
  exact le_of_eq (by field_simp)
end Wits.Gaussian.Quad

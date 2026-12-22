/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SizeRules

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Complexity
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

variable {m : ℕ → ℕ} {A : ℕ} {σ : ℚ}

theorem cap_m (hm : ∀ q, m q ^ 2 ≤ A*(q+1)) :
    Exp (fun q => (m q:ℚ)) :=
  Exp.linear (A := A) (fun q => (Nat.le_self_pow (by decide : 2 ≠ 0) (m q)).trans (hm q))

theorem cap_n (hm : ∀ q, m q ^ 2 ≤ A*(q+1)) (b : ℕ) :
    ∀ q, b*m q^2 ≤ (b*A)*(q+1) := fun q => by rw [mul_assoc];exact Nat.mul_le_mul_left b (hm q)

theorem cap_states (hm : ∀ q, m q ^ 2 ≤ A*(q+1)) :
    Exp (fun q => (stateCount (m q):ℚ)) := by
  simpa only [stateCount,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using
    (cap_m hm).add (Exp.dyadic (cap_n hm 100))

theorem cap_poly (hm : ∀ q, m q ^ 2 ≤ A*(q+1)) (σ : ℚ) :
    Exp (fun q => qB σ (m q) (100*m q^2)) := by
  have hN := Exp.linear (cap_n hm 100)
  exact (Exp.const zero_le_one).add ((((Exp.const
    (by positivity : (0:ℚ) ≤ 4*3^⌈sExp σ⌉₊)).mul hN).mul
      (hN.add (Exp.const zero_le_one)).sq).mul (Exp.dyadic (cap_n hm 5)))

theorem cap_recip (hm : ∀ q, m q ^ 2 ≤ A*(q+1)) (σ : ℚ) :
    Exp (fun q => (qFloor σ (m q))⁻¹) := by
  let C := ⌈4*(σ+1)^2⌉₊
  have h1 (q) : ⌈(m q:ℚ)^2+4*(σ+1)^2⌉₊ ≤ (A+C)*(q+1) := by
    apply Nat.ceil_le.mpr
    have hh : 4*(σ+1)^2 ≤ (C:ℚ) := Nat.le_ceil _
    rw [add_mul,Nat.cast_add]
    exact add_le_add (by exact_mod_cast hm q)
      (hh.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))
  simpa only [qFloor,lowerExp,one_div,inv_div,div_inv_eq_mul] using
    (Exp.const (by norm_num : (0:ℚ) ≤ 4)).mul (Exp.third h1)

theorem cap_lip (hm : ∀ q, m q ^ 2 ≤ A*(q+1)) (hs : 0 < σ) :
    Exp (fun q => qL σ (m q) (100*m q^2)) := by
  have hb := cap_poly hm σ
  have h0 := cap_m hm
  have h1 := h0.add (Exp.const (by positivity : (0:ℚ) ≤ 2*(σ+1)))
  have h2 := hb.add ((Exp.const (by norm_num : (0:ℚ) ≤ 2)).mul h0)
  simp only [qL,div_eq_mul_inv]
  exact (Exp.const (by norm_num : (0:ℚ) ≤ 2)).add ((hb.add (h1.mul h2)).mul (cap_recip hm σ))

theorem cap_precision (hm : ∀ q, m q ^ 2 ≤ A*(q+1)) (hs : 0 < σ) :
    Exp (fun q => (qPrecision σ q (m q))⁻¹) := by
  have h1 := (Exp.const (by norm_num : (0:ℚ) ≤ 20)).mul
    (((cap_m hm).add (Exp.const (by positivity : (0:ℚ) ≤ σ+1))).add (Exp.const zero_le_one))
  have h2 := (Exp.const (by norm_num : (0:ℚ) ≤ 100)).mul
    (Exp.dyadic (A := 4) (u := fun q => q+4) (by intro q;omega))
  have he (i : ℕ) : (qPrecision σ i (m i))⁻¹ =
      20*((m i:ℚ)+(σ+1)+1)*(100*2^(i+4)) := by
    unfold qPrecision tolerance Machine.delta
    rw [inv_div,div_div_eq_mul_div,one_div_pow,div_div_eq_mul_div,div_one,mul_assoc]
  simp_rw [he]
  exact h1.mul h2

theorem cap_obs (hm : ∀ q, m q ^ 2 ≤ A*(q+1)) (hs : 0 < σ) :
    Exp (fun q => (obsCount σ q (m q):ℚ)) := by
  simp only [obsCount,Nat.cast_add,div_eq_mul_inv]
  exact (cap_m hm).add (((cap_lip hm hs).mul (cap_precision hm hs)).ceil)

end Wits.Gaussian.Complexity

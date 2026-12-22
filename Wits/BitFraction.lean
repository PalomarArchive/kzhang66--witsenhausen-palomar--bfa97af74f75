/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BitSum

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}
variable {α : Type} {I : ι → Finset α} {F : ι → α → ℚ} {σ k : ℚ} {m₀ : ℕ → ℕ} {j : ι → ℤ}

def Fits (x : ℚ) (k : ℕ) := ∃ u v : ℤ, |u| ≤ 2^k ∧ 0 < v ∧ v ≤ 2^k ∧ x = (u:ℚ)/v

variable {x y : ℚ} {a b : ℕ}
namespace Fits
theorem of_rat (x : ℚ) : Fits x (size x) := by
  refine ⟨x.num,x.den,?_,by exact_mod_cast x.den_pos,?_,(Rat.num_div_den _).symm⟩
  · rw [← Int.natCast_natAbs]
    exact_mod_cast (show x.num.natAbs ≤ 2^size x from
      (Nat.le_add_right _ _).trans (Nat.lt_two_pow_self (n := size x)).le)
  exact_mod_cast (show x.den ≤ 2^size x from
    (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self (n := size x)).le)

theorem mono (h : Fits x a) (he : a ≤ b) : Fits x b := by
  obtain ⟨u,v,h1,h2,h3,h4⟩ := h
  exact ⟨u,v,h1.trans (by gcongr;norm_num),h2,h3.trans (by gcongr;norm_num),h4⟩

theorem integer {z : ℤ} (h : |z| ≤ 2^a) : Fits (z:ℚ) a :=
  ⟨z,1,h,by norm_num,one_le_pow₀ (by norm_num),by simp⟩

theorem abs_le (h : Fits x a) : |x| ≤ 2^a := by
  obtain ⟨u,v,h1,h2,_,rfl⟩ := h
  have hv : 1 ≤ (v:ℚ) := by exact_mod_cast (by omega : 1 ≤ v)
  rw [abs_div,abs_of_pos (by positivity : (0:ℚ) < v)]
  exact (div_le_self (abs_nonneg _) hv).trans (by exact_mod_cast h1)

theorem neg (h : Fits x a) : Fits (-x) a := by
  obtain ⟨u,v,h1,h2,h3,rfl⟩ := h
  exact ⟨-u,v,by rwa [abs_neg],h2,h3,by simp [neg_div]⟩

theorem abs (h : Fits x a) : Fits |x| a := by
  rcases le_total 0 x with hx|hx
  · rwa [abs_of_nonneg hx]
  rw [abs_of_nonpos hx]
  exact h.neg

theorem inv (h : Fits x a) : Fits x⁻¹ a := by
  obtain ⟨u,v,h1,h2,h3,rfl⟩ := h
  rcases lt_trichotomy u 0 with hu|hu|hu
  · rw [abs_of_neg hu] at h1
    exact ⟨-v,-u,by rwa [abs_neg,abs_of_pos h2],neg_pos.mpr hu,h1,by simp⟩
  · subst u
    simpa using (integer (a := a) (z := 0) (by simp))
  rw [abs_of_pos hu] at h1
  exact ⟨v,u,by rwa [abs_of_pos h2],hu,h1,by simp⟩

theorem mul (h : Fits x a) (k : Fits y b) : Fits (x*y) (a+b) := by
  obtain ⟨u,v,h1,h2,h3,rfl⟩ := h
  obtain ⟨w,z,k1,k2,k3,rfl⟩ := k
  refine ⟨u*w,v*z,?_,by positivity,?_,by push_cast;ring⟩
  · rw [abs_mul,pow_add];gcongr
  rw [pow_add];gcongr

theorem add (h : Fits x a) (k : Fits y b) : Fits (x+y) (a+b+1) := by
  obtain ⟨u,v,h1,h2,h3,rfl⟩ := h
  obtain ⟨w,z,k1,k2,k3,rfl⟩ := k
  refine ⟨u*z+w*v,v*z,?_,by positivity,?_,?_⟩
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos k2,abs_of_pos h2,pow_succ,pow_add,mul_two,mul_comm |w|]
    gcongr
  · rw [pow_succ,pow_add]
    exact (mul_le_mul h3 k3 k2.le (by positivity)).trans (by linarith [show (0:ℤ) ≤ 2^a*2^b by positivity])
  push_cast
  field_simp
end Fits

end Wits.Gaussian.BitCost

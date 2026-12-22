/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffTest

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

def factor (B : ℝ) := B + 3*B*B + B^3
theorem test_bound {A : ℝ} (hb : H.Bounds B n P) (hx : x ∈ Icc a b)
    (hd : |grad (p.fit H.T) y (H.T x)| ≤ A ∧ |hess (p.fit H.T) y (H.T x)| ≤ A ∧
      |jerk (p.fit H.T) y (H.T x)| ≤ A) :
    |H.testDD y x| ≤ factor B*A/p.k^2 := by
  have h0 := zero_le_one.trans hb.one
  have hA := (abs_nonneg _).trans hd.1
  rw [testDD,abs_div,abs_of_pos p.Kpos]
  apply div_le_div_of_nonneg_right _ p.Kpos.le
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3)]
  rw [factor,add_mul,add_mul]
  gcongr
  · exact hb.j _ hx
  · exact hd.1
  · exact hb.d _ hx
  · exact hb.q _ hx
  · exact hd.2.1
  · exact hb.d _ hx
  · exact hd.2.2

theorem psi_rem {A : ℝ} (hb : H.Bounds B n P) (hx : x ∈ Icc a b)
    (ha : 0 ≤ A) (hd : ∀ v, |v| ≤ B → |hess (p.fit H.T) y v| ≤ A) :
    |psi (p.fit H.T) y (P x)-psi (p.fit H.T) y (H.T x) -
      (P x-H.T x)*grad (p.fit H.T) y (H.T x)| ≤ A*(P x-H.T x)^2 := by
  have hl := linear_jet (convex_uIcc (H.T x) (P x)) (fun _ _ h1 h2 => within_length h1 h2)
    (g := grad (p.fit H.T) y) (h := hess (p.fit H.T) y)
    (fun u _ => (psi_derivative _ _ u).hasDerivWithinAt)
    (fun u _ => (grad_deriv _ _ u).hasDerivWithinAt)
    (fun u hu => hd u (abs_le.mpr
      (uIcc_subset_Icc (abs_le.mp (hb.orig x hx)) (abs_le.mp (hb.proj x hx)) hu)))
    ha left_mem_uIcc right_mem_uIcc
  rwa [sq_abs] at hl

theorem test_rem {A D E : ℝ} (inv_bound : ∀ x ∈ Icc a b, 1/H.d x ≤ E*B) {M : Mesh a b n} (hb : H.Bounds B n P)
    (hx : x ∈ Icc a b) (hw : ∀ i < n, M.width i ≤ D/(n:ℝ))
    (ha : 0 ≤ A)
    (hd : ∀ v, |v| ≤ B → |grad (p.fit H.T) y v| ≤ A ∧ |hess (p.fit H.T) y v| ≤ A ∧
      |jerk (p.fit H.T) y v| ≤ A) :
    |grad (p.fit H.T) y (H.T x)-H.perturb M y x| ≤
      (E*factor B*D^2)*A*(B/(n:ℝ)^2) := by
  have h0 := zero_le_one.trans hb.one
  have hh := interp_grid (by unfold factor;positivity : 0 ≤ factor B*A/p.k^2)
    (fun _ h => H.test_first y h) (fun _ h => H.test_next y h)
    (fun z h => test_bound hb h (hd _ (hb.orig z h))) hw hx
  have he := H.positive x hx
  have hk := p.Kpos
  have eq : grad (p.fit H.T) y (H.T x)-H.perturb M y x =
      (p.k^2/H.d x)*(H.test y x-M.line (H.test y) x) := by
    unfold perturb test
    have hk0 := p.hk
    have hs0 := p.hs
    field_simp
  rw [eq,abs_mul,abs_of_pos (div_pos hk he),abs_sub_comm]
  apply (mul_le_mul_of_nonneg_left hh (div_pos hk he).le).trans
  have hn := hb.pos
  have hkk : p.k ≠ 0 := by intro h;rw [h] at hk;norm_num at hk
  have hw' : 1/H.d x ≤ E*B := by
    exact inv_bound x hx
  rw [show p.k^2/H.d x*(factor B*A/p.k^2*(D/(n:ℝ))^2) =
    (1/H.d x)*(factor B*D^2*A/(n:ℝ)^2) by field_simp]
  exact (mul_le_mul_of_nonneg_right hw' (by unfold factor;positivity :
    0 ≤ factor B*D^2*A/(n:ℝ)^2)).trans_eq (by ring)
end Branch

end Wits.Gaussian.Spline.Off

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CurveTheorem

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {E : Set ℝ} (H : Branch p a b) {M : Mesh a b n}

def pinned (E : Set ℝ) (M : Mesh a b n) (P : ℝ → ℝ) :=
  (∀ x ∉ Icc a b, P x = H.T x) ∧ M.affine P ∧
  (∀ x ∈ E, P x = H.T x) ∧ ∀ V, M.affine V → (∀ x ∈ E, V x = H.T x) →
    H.normErr P ≤ H.normErr V

theorem node_test_value (M : Mesh a b n) (hj : j ≤ n) (x : ℝ) :
    nodeTest M x (M.edge j) = tip x (M.edge j) := M.line_node _ hj
theorem test_off (M : Mesh a b n) (he : E ⊆ {a,b}) (hx : x ∉ E) :
    ∀ u ∈ E, nodeTest M x u = 0 := by
  intro u hu
  have hn : u ≠ x := by rintro rfl;contradiction
  have h : nodeTest M x u = tip x u := by
    rcases he hu with h|h
    · rw [show u = M.edge 0 from Eq.trans h M.left.symm]
      exact node_test_value _ (Nat.zero_le _) _
    rw [show u = M.edge n from Eq.trans h M.right.symm]
    exact node_test_value _ le_rfl _
  rw [h,tip,if_neg hn]
theorem pin_normal (hp : H.pinned E M P) {V : ℝ → ℝ} (hv : M.affine V) (heq : ∀ x ∈ E, V x = 0) :
    (∫ x in Icc a b, H.w x*(H.T x-P x)*V x) = 0 := by
  have h := H.cont.fun_sub (M.continuous hp.2.1)
  have h1 := (H.wc.fun_mul (h.fun_pow 2)).integrableOn_compact (μ := volume) isCompact_Icc
  have h2 := ((H.wc.fun_mul h).fun_mul (M.continuous hv)).integrableOn_compact (μ := volume) isCompact_Icc
  have h3 := (H.wc.fun_mul ((M.continuous hv).fun_pow 2)).integrableOn_compact (μ := volume) isCompact_Icc
  apply zero_linear (B := ∫ x in Icc a b, H.w x*V x^2)
  intro t
  have hm := hp.2.2.2 _ (add_affine hp.2.1 hv t) (fun x hx => by
    simp only [heq x hx,mul_zero,sub_zero,hp.2.2.1 x hx])
  unfold normErr at hm
  have he : (fun x => H.w x*(H.T x-(P x-t*V x))^2) =
      fun x => H.w x*(H.T x-P x)^2 +
        (2*t*(H.w x*(H.T x-P x)*V x) + t^2*(H.w x*V x^2)) := by
    ext x;ring
  have h4 : IntegrableOn (fun x => 2*t*(H.w x*(H.T x-P x)*V x) + t^2*(H.w x*V x^2))
      (Icc a b) volume := (h2.const_mul (2*t)).fun_add (h3.const_mul (t^2))
  rw [he,integral_add h1 h4,
    integral_add (h2.const_mul (2*t)) (h3.const_mul (t^2)),integral_const_mul,integral_const_mul] at hm
  exact (le_add_iff_nonneg_right _).mp hm

theorem pin_force (hp : H.pinned E M P) (he : E ⊆ {a,b}) (hx : x ∉ E) :
    (∫ y in Icc a b, H.force M P x y) = 0 := by
  unfold force
  rw [integral_const_mul,H.pin_normal hp (V := nodeTest M x) (M.line_affine _) (test_off M he hx),mul_zero]
end Branch

end Wits.Gaussian.Spline

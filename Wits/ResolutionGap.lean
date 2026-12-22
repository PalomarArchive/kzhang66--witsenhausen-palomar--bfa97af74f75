/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionChosen
public import Wits.GainMass

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

variable {p : Parameters} {S h T : ℝ → ℝ} {a b C : ℝ}
def control (p : Parameters) (a b C : ℝ) : Prop := ∀ x ∈ Icc a b, ∀ v : ℝ,
    (v-x)^2 ≤ x^2+(2*p.σ)^2 → 3*|v|+2*p.σ ≤ C

theorem center_row (hc : Continuous h) (hm : Monotone h)
    (hg : ∀ y, |h y| ≤ 2*|y|+2*p.σ)
    (ho : ∀ x, Opt (p.k^2) (R h) x (T x))
    (he : ∀ x, row (p.k^2) (R h) x (T x) ≤ p.k^2*(x^2+(2*p.σ)^2))
    (hC : control p a b C) (hab : a ≤ b) (v : ℝ) :
    ∃ m ∈ Icc a b, ∀ x ∈ Icc a b, p.k^2 / D p C*(x-m)^2 ≤
      row (p.k^2) (R h) x v - row (p.k^2) (R h) x (T x) := by
  have hs := p.hs
  have hb (x) (hx : x ∈ Icc a b) : 3*|T x|+2*p.σ ≤ C := by
    apply hC x hx
    apply le_of_mul_le_mul_left _ p.Kpos
    exact (le_add_of_nonneg_right (R_nn h _)).trans (he _)
  have ht := response_cont ho (fun x => growth p.Kpos (R_nn h _) (by positivity) (he x))
  have he' : Continuous (fun x => row (p.k^2) (R h) x v) := by unfold row;fun_prop
  apply center_sq (s := fun x => 2*p.k^2*(T x-v)) hab (he'.fun_sub ht)
    (fun x => sub_nonneg.mpr (ho x v))
  · intro x _ y _
    have hh := ho y (T x)
    unfold Remote.score at *
    unfold row at *
    linarith only [hh]
  intro x hx y hy hxy
  have hh := state_compare hc hm hg (ho x) (ho y) (mono_choice p.Kpos ho hxy) (hb x hx) (hb y hy)
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (D_pos _ _)]
  linarith only [mul_le_mul_of_nonneg_left hh p.Kpos.le]

theorem reduced (ha : Admissible p.source S h) :
    ∃ U d g : ℝ → ℝ, Admissible p.source U d ∧ (∀ x, U x = g (S x)) ∧
      (∫ x, U x ∂p.source) = (0:ℝ) ∧ p.cost U d ≤ p.k^2*p.σ^2 ∧ p.cost U d ≤ p.cost S h := by
  rcases le_total (p.cost S h) (p.k^2*p.σ^2) with h0|h0
  · let b := ∫ x, S x ∂p.source
    obtain ⟨ht,he⟩ := p.translation ha b
    have hj : p.cost (fun x => S x-b) (fun y => h (y+b)-b) ≤ p.cost S h := by
      rw [he]
      change p.cost S h + p.k^2*(b^2-2*b*b) ≤ _
      linarith only [sq_nonneg (p.k*b)]
    refine ⟨_,_,fun u => u-b,ht,fun _ => rfl,?_,hj.trans h0,hj⟩
    rw [integral_sub (p.first_moment ha) (integrable_const b),integral_const,
      probReal_univ,one_smul]
    exact sub_self _
  exact ⟨_,_,fun _ => 0,p.zero_policy.1,fun _ => rfl,by simp,p.zero_policy.2.le,p.zero_policy.2.le.trans h0⟩

end Wits.Gaussian.Resolution

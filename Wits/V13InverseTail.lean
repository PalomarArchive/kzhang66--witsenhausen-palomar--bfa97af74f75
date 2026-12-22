/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13InverseAllocation
public import Wits.BoxActual
public import Wits.Moments

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Inverse
open Central Refit Knots
variable {u v d w f₀ q r : ℝ} {f : ℝ → ℝ}

def Pzero (p : Parameters) (q x : ℝ) :=
  p.k^2*(3*|x|+cap p q)^2+(6*|x|+3*cap p q+2+q)^2

theorem risk (hq : 0 ≤ q) (hg : ∀ y, |g y| ≤ 2*|y|+q) (v : ℝ) :
    R g v ≤ (2+(3*|v|+q))^2 := by
  rw [← major_mean]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (major_integrable _) ?_
  refine .of_forall fun z => major_bound (by positivity) ?_
  linarith only [abs_sub v (g (v+z)),hg (v+z),abs_add_le v z]

theorem constant_tail (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    (hv : |v| ≤ 2*|x| + cap p q) :
    Knots.bill p A x v ≤ Pzero p q x := by
  have hq := (Real.sqrt_nonneg _).trans hm
  have hk := cap_pos p hq
  have hf := pow_le_pow_left₀ (abs_nonneg (v-x))
    (show |v-x| ≤ 3*|x|+cap p q by linarith only [abs_sub v x,hv]) 2
  rw [sq_abs] at hf
  apply add_le_add (mul_le_mul_of_nonneg_left hf (sq_nonneg _))
  apply (risk hq (input_bounds h hm).2.2.1 v).trans
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hv]) 2

theorem inner_trace (h : Response p A B) (hm : Real.sqrt (∫ z, A z^2 ∂p.source) ≤ q)
    (hv : v ∈ closure (B '' Icc (-r) r)) (hx : r ≤ |x|) :
    Knots.bill p A x v ≤ Pzero p q x := by
  apply constant_tail h hm
  have he : closure (B '' Icc (-r) r) ⊆ {v | |v| ≤ 2*|x|+cap p q} := by
    refine closure_minimal ?_ (isClosed_le continuous_abs continuous_const)
    rintro _ ⟨z,hz,rfl⟩
    exact (row_cap h hm z).trans (by linarith only [(abs_le.mpr hz).trans hx])
  exact he hv

theorem moment (p : Parameters) (n : ℕ) :
    Integrable (fun x => |x|^n) p.source := by
  rw [← TableBound.rescaled p,integrable_map_measure (by fun_prop : Measurable
    (fun x : ℝ => |x|^n)).aestronglyMeasurable (by fun_prop)]
  apply ((Transfer.noise_int n).abs.const_mul (|p.σ|^n)).congr
  filter_upwards with z
  simp [Function.comp_apply,abs_mul,mul_pow,abs_pow,Real.norm_eq_abs]

theorem tail_moment (p : Parameters) (q : ℝ) :
    Integrable (fun x => |x|^16*Pzero p q x) p.source := by
  let c := 3*cap p q+2+q
  have he := (((moment p 18).const_mul (9*p.k^2+36)).add
    ((moment p 17).const_mul (6*p.k^2*cap p q + 12*c))).add
    ((moment p 16).const_mul (p.k^2*(cap p q)^2 + c^2))
  apply he.congr
  filter_upwards with x
  simp only [Pi.add_apply,Pzero,c]
  ring
end Inverse

end Wits.Gaussian.V13

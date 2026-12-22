/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackPair
public import Wits.V13PackSemigroup

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

def Ordered (P : Set ℝ) (d c h b k : ℝ) :=
  ∀ x y, Rel P d h x y → heat (grid d) c b y ≤ heat P c b x + k

def fine (c s h : ℝ) := c*s^4/h^4

theorem paired_bound (hd : 0 < d) (ha : Apart P d) (hh : 0 < h)
    (hc : 0 ≤ c) (hk : 0 ≤ k) (ho : Ordered P d c h b k)
    (hr : Rel P d h x y) (s z : ℝ) :
    heat (grid d) c b (y+s*z)+heat (grid d) c b (y-s*z) ≤
      (heat P c b (x+s*z)+heat P c b (x-s*z)) + (2*k+2*fine c s h*z^4) := by
  by_cases hu : |s*z| ≤ h
  · have hf : 0 ≤ fine c s h*z^4 := by unfold fine;positivity
    rcases couple hd ha hu hr with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      linarith only [ho _ _ h1,ho _ _ h2,hf]
  have hn := pow_le_pow_left₀ hh.le (not_le.mp hu).le 4
  rw [show |s*z|^4 = s^4*z^4 by rw [← mul_pow,show |s*z|^4 = (|s*z|^2)^2 by ring,sq_abs];ring] at hn
  have hf : c ≤ fine c s h*z^4 := by
    rw [fine,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hn hc).trans_eq (by ring)
  linarith only [hk,hf,heat_le (grid d) hc (y+s*z) b,heat_le (grid d) hc (y-s*z) b,
    heat_nn P hc (x+s*z) b,heat_nn P hc (x-s*z) b]

theorem propagate (hd : 0 < d) (ha : Apart P d) (hh : 0 < h)
    (hc : 0 ≤ c) (hk : 0 ≤ k) (ho : Ordered P d c h b k)
    (he : r^2 = s^2+b^2) : Ordered P d c h r (k+3*fine c s h) := by
  intro x y hr
  have hi (Q : Set ℝ) (v : ℝ) :
      Integrable (fun z => heat Q c b (v+s*z)+heat Q c b (v-s*z)) noise :=
    (heat_int Q hc b (f := fun z => v+s*z) (by fun_prop)).add
       (heat_int Q hc b (f := fun z => v-s*z) (by fun_prop))
  have hj : Integrable (fun z => 2*k+2*fine c s h*z^4) noise :=
    (integrable_const _).add ((noise_int 4).const_mul _)
  have he' := integral_mono (hi (grid d) y) ((hi P x).add hj)
    (fun z => paired_bound hd ha hh hc hk ho hr s z)
  simp only [Pi.add_apply] at he'
  rw [integral_add (hi P x) hj,symmetric _ hc _ _ _ _ he,symmetric _ hc _ _ _ _ he,
    integral_add (integrable_const _) ((noise_int 4).const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,noise_four] at he'
  linarith
end Wits.Gaussian.V13.Fin.Pack

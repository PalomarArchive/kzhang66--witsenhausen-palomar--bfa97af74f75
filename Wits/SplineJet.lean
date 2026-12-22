/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SplineSaving

@[expose] public section
/- Quantitative Taylor and nodal interpolation remainders valid on closed
   intervals, by the mean value inequality for derivatives within the interval. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.Spline
set_option maxHeartbeats 1400000
variable {s : Set ℝ} {f g h j : ℝ → ℝ} {M d : ℝ}
theorem linear_jet (cs : Convex ℝ s) (hd : ∀ x y, x ∈ s → y ∈ s → |x-y| ≤ d)
    (hf : ∀ x ∈ s, HasDerivWithinAt f (g x) s x)
    (hg : ∀ x ∈ s, HasDerivWithinAt g (h x) s x)
    (hh : ∀ x ∈ s, |h x| ≤ M) (hm : 0 ≤ M) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |f y-f x-(y-x)*g x| ≤ M*d^2 := by
  have hd' : 0 ≤ d := (abs_nonneg _).trans (hd x x hx hx)
  have h1 (z : ℝ) (hz : z ∈ s) : ‖g z-g x‖ ≤ M*d := by
    have hl := cs.norm_image_sub_le_of_norm_hasDerivWithin_le hg
      (fun a ha => (Real.norm_eq_abs _).le.trans (hh a ha)) hx hz
    rw [Real.norm_eq_abs (z-x)] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (hd z x hz hx) hm)
  have h2 (z : ℝ) (hz : z ∈ s) :
      HasDerivWithinAt (fun t => f t-t*g x) (g z-g x) s z := by
    simpa using! (hf z hz).sub (((hasDerivAt_id' z).mul_const (g x)).hasDerivWithinAt)
  have e := cs.norm_image_sub_le_of_norm_hasDerivWithin_le h2 h1 hx hy
  rw [Real.norm_eq_abs,Real.norm_eq_abs,show f y-y*g x-(f x-x*g x)=f y-f x-(y-x)*g x by ring] at e
  exact e.trans ((mul_le_mul_of_nonneg_left (hd y x hy hx) (by positivity : 0 ≤ M*d)).trans_eq
    (by ring))

theorem quadratic_jet (cs : Convex ℝ s) (hd : ∀ x y, x ∈ s → y ∈ s → |x-y| ≤ d)
    (hf : ∀ x ∈ s, HasDerivWithinAt f (g x) s x)
    (hg : ∀ x ∈ s, HasDerivWithinAt g (h x) s x)
    (hh : ∀ x ∈ s, HasDerivWithinAt h (j x) s x)
    (hj : ∀ x ∈ s, |j x| ≤ M) (hm : 0 ≤ M) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |f y-f x-(y-x)*g x-(y-x)^2*h x/2| ≤ M*d^3 := by
  have h1 (z : ℝ) (hz : z ∈ s) : ‖g z-g x-(z-x)*h x‖ ≤ M*d^2 :=
    (Real.norm_eq_abs _).le.trans (linear_jet cs hd hg hh hj hm hx hz)
  have h2 (z : ℝ) (hz : z ∈ s) :
      HasDerivWithinAt (fun t => f t-t*g x-(t-x)^2*h x/2) (g z-g x-(z-x)*h x) s z := by
    convert ((hf z hz).sub (((hasDerivAt_id' z).mul_const (g x)).hasDerivWithinAt)).sub
      (((((hasDerivAt_id' z).sub_const x).pow 2).mul_const (h x)).div_const 2).hasDerivWithinAt using 1
    ring
  have e := cs.norm_image_sub_le_of_norm_hasDerivWithin_le h2 h1 hx hy
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at e
  convert e.trans (mul_le_mul_of_nonneg_left (hd y x hy hx) (by positivity : 0 ≤ M*d^2)) using 1
  · congr 1;ring
  · ring

def blend (A B t : ℝ) := (1-t)*A+t*B
theorem blend_error {a b t x : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hx : x = blend a b t)
    (hl : |f a-f x-(a-x)*g x| ≤ M) (hr : |f b-f x-(b-x)*g x| ≤ M) :
    |blend (f a) (f b) t - f x| ≤ M := by
  have he : blend (f a) (f b) t - f x = (1-t)*(f a-f x-(a-x)*g x) + t*(f b-f x-(b-x)*g x) := by
    rw [hx];unfold blend;ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg ht]
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left hr ht]

theorem interpolation {a b t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x)
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (h x) (Icc a b) x)
    (hh : ∀ x ∈ Icc a b, |h x| ≤ M) (hm : 0 ≤ M) :
    |blend (f a) (f b) t - f (blend a b t)| ≤ M*(b-a)^2 := by
  have hd : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → |x-y| ≤ b-a := by
    rintro x y ⟨h1,h2⟩ ⟨h3,h4⟩
    rw [abs_le];constructor <;> linarith
  have hx : blend a b t ∈ Icc a b := by unfold blend;constructor <;> nlinarith
  exact blend_error ht hu rfl
    (linear_jet (convex_Icc a b) hd hf hg hh hm hx (left_mem_Icc.mpr hab))
    (linear_jet (convex_Icc a b) hd hf hg hh hm hx (right_mem_Icc.mpr hab))

theorem test_curvature {T g h F p q : ℝ → ℝ} {x l K : ℝ}
    (ht : HasDerivAt T (g x) x) (hg : HasDerivAt g (h x) x) (hh : HasDerivAt h l x)
    (hf : HasDerivAt F (p (T x)) (T x)) (hp : HasDerivAt p (q (T x)) (T x)) :
    HasDerivAt (fun u => (h u * F (T u) + (g u)^2*p (T u))/K)
      ((l*F (T x)+3*g x*h x*p (T x)+(g x)^3*q (T x))/K) x := by
  convert ((hh.mul (hf.comp x ht)).add ((hg.pow 2).mul (hp.comp x ht))).div_const K using 1
  all_goals first | rfl | (simp only [Pi.pow_apply, Function.comp_apply]; ring)
theorem psi_derivative (h : ℝ → ℝ) (y v : ℝ) :
    HasDerivAt (psi h y) ((1+(v-h y)*(y-v))*gaussianPDFReal v 1 y) v := by
  have e : (fun t => gaussianPDFReal t 1 y) = fun t => unitFactor*W t y := by
    ext x;rw [normalize,W,W,sub_sq_comm]
  have e' : HasDerivAt (fun t => gaussianPDFReal t 1 y) ((y-v)*gaussianPDFReal v 1 y) v := by
    change HasDerivAt (fun t => gaussianPDFReal t 1 y)
      ((y-v)*(fun t => gaussianPDFReal t 1 y) v) v
    rw [e]
    convert (WD v y).const_mul unitFactor using 1
    ring
  convert ((hasDerivAt_id' v).sub_const (h y)).mul e' using 1 <;> first | rfl | ring
end Wits.Gaussian.Spline

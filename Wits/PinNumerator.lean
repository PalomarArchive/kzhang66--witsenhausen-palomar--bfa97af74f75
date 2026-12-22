/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PinRemainder
public import Wits.PinOrth

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {E : Set ℝ} {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}
theorem pin_numerator_rate (hE' : E ⊆ {a,b}) (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.pinned E (M n) (U n)) :
    ∃ C > 0, ∀ᶠ n in atTop, (∀ x ∈ Icc a b, |U n x| ≤ C) ∧ ∀ y,
      |numerator p.source (Icc a b) (U n) H.T (p.fit H.T) y| ≤ majorant C y/(L n:ℝ)^3 := by
  obtain ⟨B,hB,hb⟩ := pin_bounds hE' hl hg hp
  obtain ⟨_,h0⟩ := hb.exists
  obtain ⟨A,hA,hg'⟩ := psi_all hB h0.recver
  obtain ⟨D,hD,hd⟩ := H.width_le
  obtain ⟨E,hE,he⟩ := H.lower_deriv
  have hb' := zero_lt_one.trans_le hB
  have ha := hb'.trans_le hA
  let V := 1+E*factor B*D^2
  have hv : 1 ≤ V := le_add_of_nonneg_right (by unfold factor;positivity)
  obtain ⟨W,hW,hw⟩ := cont_bound H.wc
  let F := 2*V*B^2 + W*B*(B/p.k^2)*(2*D)
  let C := max A (F*A)
  have hc : A ≤ C := le_max_left _ _
  refine ⟨C,ha.trans_le hc,?_⟩
  filter_upwards [hb] with n hn
  refine ⟨fun x hx => (hn.proj x hx).trans (hA.trans hc),?_⟩
  intro y
  have hm : 0 < majorant A y := by unfold majorant;positivity
  have hvm := mul_pos (zero_lt_one.trans_le hv) hm
  have h' : ∀ x ∈ Icc a b,
      |grad (p.fit H.T) y (H.T x)-H.perturb (M n) y x| ≤ V*majorant A y*(B/(L n:ℝ)^2) := by
    intro x hx
    have hi (u) (hu : u ∈ Icc a b) : 1/H.d u ≤ E*B :=
      (he _ hu).trans (le_mul_of_one_le_right hE.le hB)
    exact (test_rem hi hn hx (hd (hg n)) hm.le (hg' y)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hm.le) (by positivity))
  obtain ⟨hi,ho⟩ := H.pin_orth (hp n) y
  have h := numerator_minus (H.pin_meas (hp n)) H.meas _ _ y hvm.le hi
    hn.err measurableSet_Icc h' (fun x hx => (psi_rem hn hx hm.le (fun v hv => (hg' y v hv).2.1)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hm.le hv) (sq_nonneg _)))
  have ht (x) (hx : x ∈ Icc a b) : |H.test y x| ≤ B*majorant A y/p.k^2 := by
    rw [test,abs_div,abs_mul,abs_of_nonneg (sq_nonneg p.k)]
    exact div_le_div_of_nonneg_right (mul_le_mul (hn.d _ hx) (hg' y _ (hn.orig x hx)).1
      (abs_nonneg _) hb'.le) (sq_nonneg _)
  have hh (x) (hx : x ∈ Icc a b) : |(M n).line (H.test y) x| ≤ B*majorant A y/p.k^2 := by
    simpa only [indicator_univ] using line_bounded (by positivity) ht hx univ (M n)
  have hq := endpoint_pair hE' (hp n) ((M n).line_affine _) (hd (hg n)) hW.le hw
    (by positivity) hn.err (by positivity) hh
  rw [ho] at h
  have hz := abs_sub_le (numerator p.source (Icc a b) (U n) H.T (p.fit H.T) y)
    (-H.pair (H.T-U n) ((M n).line (H.test y))) 0
  rw [sub_zero,sub_zero,abs_neg] at hz
  apply (hz.trans (add_le_add h hq)).trans
  apply le_trans _ (div_le_div_of_nonneg_right (enlarge ha.le hc
    (show F*A ≤ C from le_max_right _ _) y) (pow_nonneg (Nat.cast_nonneg _) 3))
  have hone : (1:ℝ) ≤ L n := by exact_mod_cast (M n).hn
  apply le_trans (add_le_add_left (le_mul_of_one_le_right (by positivity :
      0 ≤ 2*(V*majorant A y)*(B/(L n:ℝ)^2)^2) hone) _)
  unfold F
  have := (M n).hn
  apply le_of_eq
  have hk := p.hk
  field_simp
end Branch
end Wits.Gaussian.Spline

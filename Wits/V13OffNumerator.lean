/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffRemainder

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

theorem lower_deriv (H : Branch p a b) :
    ∃ E > 0, ∀ x ∈ Icc a b, 1/H.d x ≤ E := by
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr H.ab.le) H.dc
  exact ⟨_,one_div_pos.mpr (H.positive _ hu),fun _ hx =>
    one_div_le_one_div_of_le (H.positive u hu) (hmin hx)⟩

theorem numerator_rate (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) :
    ∃ C > 0, ∀ᶠ n in atTop, (∀ x ∈ Icc a b, |U n x| ≤ C) ∧ ∀ y,
      |numerator p.source (Icc a b) (U n) H.T (p.fit H.T) y| ≤ majorant C y/(L n:ℝ)^4 := by
  obtain ⟨B,hB,hb⟩ := bounds hl hg hp
  obtain ⟨_,h0⟩ := hb.exists
  obtain ⟨A,hA,hg'⟩ := psi_all hB h0.recver
  obtain ⟨D,hD,hd⟩ := H.width_le
  obtain ⟨E,hE,he⟩ := H.lower_deriv
  have hb' := zero_lt_one.trans_le hB
  have ha := hb'.trans_le hA
  let V := 1+E*factor B*D^2
  have hv : 1 ≤ V := le_add_of_nonneg_right (by unfold factor;positivity)
  let C := max A (2*V*B^2*A)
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
  obtain ⟨hi,ho⟩ := H.perturb_orth (hp n) y
  have h := numerator_estimate (H.proj_meas (hp n)) H.meas _ _ y hvm.le hi ho
    hn.err measurableSet_Icc h' (fun x hx => (psi_rem hn hx hm.le (fun v hv => (hg' y v hv).2.1)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hm.le hv) (sq_nonneg _)))
  apply h.trans
  apply le_trans _ (div_le_div_of_nonneg_right (enlarge ha.le hc
    (show 2*V*B^2*A ≤ C from le_max_right _ _) y) (pow_nonneg (Nat.cast_nonneg _) 4))
  rw [div_pow,← pow_mul,show (2*2:ℕ) = 4 by decide]
  exact le_of_eq (by ring)
end Branch

end Wits.Gaussian.Spline.Off

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PinEdgeBound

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

theorem pin_difference {M : Mesh a b n} (hp : H.projects M P) (hq : H.pinned E M f) :
    H.normErr f - H.normErr P = H.pair (H.T-f) (P-f) := by
  have hf := affine_diff hp.2.1 hq.2.1
  have ho := H.normal hp hf
  rw [H.square_split hp.2.1 hq.2.1 ho,add_sub_cancel_left]
  conv_rhs => rw [← sub_zero (H.pair (H.T-f) (P-f)),← ho]
  unfold pair
  simp only [Pi.sub_apply]
  have h₁ := H.pair_int (H.cont.sub (M.continuous hq.2.1)) (M.continuous hf)
  have h₂ := H.pair_int (H.cont.sub (M.continuous hp.2.1)) (M.continuous hf)
  simp only [Pi.sub_apply] at h₁ h₂
  rw [← integral_sub h₁ h₂]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem pin_fifth (he : E ⊆ {a,b}) (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    {Q : ℕ → ℝ → ℝ} (hp : ∀ n, H.projects (M n) (U n)) (hq : ∀ n, H.pinned E (M n) (Q n)) :
    ∃ C > 0, ∀ᶠ n in atTop, 0 ≤ H.normErr (Q n) - H.normErr (U n) ∧
      |H.normErr (Q n) - H.normErr (U n)| ≤ C/(L n:ℝ)^5 := by
  obtain ⟨D,hD,hd⟩ := H.width_le
  obtain ⟨W,hW,hw⟩ := cont_bound H.wc
  obtain ⟨A,hA,ha⟩ := uniform_error hl hg hp
  obtain ⟨C,hC,hc⟩ := pin_uniform he hl hg hq
  refine ⟨W*C*(A+C)*(2*D),by positivity,?_⟩
  filter_upwards [ha,hc] with n han hcn
  refine ⟨sub_nonneg.mpr ((hp n).2.2 _ (hq n).2.1),?_⟩
  have hb (x) (hx : x ∈ Icc a b) : |(U n-Q n) x| ≤ (A+C)/(L n:ℝ)^2 := by
    rw [Pi.sub_apply,add_div]
    exact (abs_sub_le (U n x) (H.T x) (Q n x)).trans
      (add_le_add (han _ hx) (by rw [abs_sub_comm];exact hcn _ hx))
  rw [pin_difference (hp n) (hq n)]
  apply (endpoint_pair he (hq n) (affine_diff (hp n).2.1 (hq n).2.1) (hd (hg n))
    hW.le hw (by positivity) hcn (by positivity) hb).trans_eq
  have := (M n).hn
  field_simp
end Branch
end Wits.Gaussian.Spline

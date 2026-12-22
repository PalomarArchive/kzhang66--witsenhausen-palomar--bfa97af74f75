/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffModel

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

structure Bounds (H : Branch p a b) (B : ℝ) (n : ℕ) (P : ℝ → ℝ) : Prop where
  one : 1 ≤ B
  pos : 0 < n
  orig : ∀ x ∈ Icc a b, |H.T x| ≤ B
  proj : ∀ x ∈ Icc a b, |P x| ≤ B
  err : ∀ x ∈ Icc a b, |P x-H.T x| ≤ B/(n:ℝ)^2
  d : ∀ x ∈ Icc a b, |H.d x| ≤ B
  q : ∀ x ∈ Icc a b, |H.q x| ≤ B
  j : ∀ x ∈ Icc a b, |H.j x| ≤ B
  recver : ∀ y, |p.fit H.T y| ≤ 2*|y|+B

theorem bounds (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) :
    ∃ B ≥ 1, ∀ᶠ n in atTop, H.Bounds B (L n) (U n) := by
  obtain ⟨C,hC,hc⟩ := uniform_error hl hg hp
  obtain ⟨T,hT,ht⟩ := cont_bound H.cont
  obtain ⟨D,hD,hd⟩ := cont_bound H.dc
  obtain ⟨Q,hQ,hq⟩ := cont_bound H.qc
  obtain ⟨J,hJ,hj⟩ := H.jet_bound
  obtain ⟨R,hR,_,hr⟩ := H.post_bound
  let B := 1+C+T+D+Q+J+R
  have hb : 1 ≤ B := by unfold B;linarith
  refine ⟨B,hb,?_⟩
  filter_upwards [hc] with n hh
  have hn := (M n).hn
  have h1 : 1 ≤ (L n:ℝ) := by exact_mod_cast hn
  refine ⟨hb,hn,fun x hx => (ht _ hx).trans (by unfold B;linarith),?_,
    fun x hx => (hh _ hx).trans (div_le_div_of_nonneg_right (by unfold B;linarith) (sq_nonneg _)),
    fun x hx => (hd _ hx).trans (by unfold B;linarith),fun x hx => (hq _ hx).trans (by unfold B;linarith),
    fun x hx => (hj _ hx).trans (by unfold B;linarith),fun y => (hr y).trans (by unfold B;linarith)⟩
  intro x hx
  have hh' := (hh x hx).trans (div_le_self hC.le (one_le_pow₀ h1))
  unfold B
  linarith [abs_sub_le (U n x) (H.T x) 0,ht x hx,show |U n x-0| = |U n x| by simp,
    show |H.T x-0| = |H.T x| by simp]
end Branch

end Wits.Gaussian.Spline.Off

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteClasses

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

open Classical in
def pick (h : ℝ → ℝ) (S : Set ℝ) : ℝ :=
  if ex : ∃ x ∈ S, IsMinOn (R h) S x then ex.choose else 0

def rep (h : ℝ → ℝ) (P : Set ℝ) (ℓ u : ℝ) := pick h (cluster P ℓ u)
def reps (h : ℝ → ℝ) (P : Set ℝ) (ℓ : ℝ) := rep h P ℓ '' P

variable (H : Criteria h k ℓ d A P)
include H

theorem rep_spec (hu : u ∈ P) :
    rep h P ℓ u ∈ P ∧ |u-rep h P ℓ u| < ℓ ∧ R h (rep h P ℓ u) ≤ R h u := by
  have hmin := cluster_min H hu
  have hrep : rep h P ℓ u ∈ cluster P ℓ u ∧
      IsMinOn (R h) (cluster P ℓ u) (rep h P ℓ u) := by
    unfold rep pick
    rw [dif_pos hmin]
    exact hmin.choose_spec
  obtain ⟨h1,h2⟩ := (cluster_iff H hu).mp hrep.1
  exact ⟨h1,h2,hrep.2 (cluster_self H hu)⟩

theorem rep_fixed (hu : u ∈ reps h P ℓ) : u ∈ P ∧ rep h P ℓ u = u := by
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨hy,he,_⟩ := rep_spec H hx
  exact ⟨hy,congrArg (pick h) (cluster_eq H hx hy he).symm⟩

theorem reps_apart (hu : u ∈ reps h P ℓ) (hv : v ∈ reps h P ℓ) (hne : u ≠ v) :
    d < |u-v| := by
  obtain ⟨hx,hu'⟩ := rep_fixed H hu
  obtain ⟨hy,hv'⟩ := rep_fixed H hv
  apply (alternatives H hx hy).resolve_left
  intro hh
  exact hne (hu'.symm.trans ((congrArg (pick h) (cluster_eq H hx hy hh)).trans hv'))

theorem rep_square (hu : u ∈ P) :
    (u-rep h P ℓ u)^2*TableBound.Q (ℓ/2) ≤ 2*R h u := by
  obtain ⟨_,hh,he⟩ := rep_spec H hu
  have ht : TableBound.Q (ℓ/2) ≤ TableBound.Q (|u-rep h P ℓ u|/2) :=
    measureReal_mono (Ici_subset_Ici.mpr (by linarith : |u-rep h P ℓ u|/2 ≤ ℓ/2))
  have hs := overlap H.meas (H.fc u) (H.fc (rep h P ℓ u))
  rw [sq_abs] at hs
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans (by linarith only [hs,he])
end Wits.Gaussian.V13.Fin

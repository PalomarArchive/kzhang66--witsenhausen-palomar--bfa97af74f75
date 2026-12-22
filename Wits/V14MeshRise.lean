/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14MeshCut

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Spline Central
open Function
variable {p : Parameters} {a b l t v x y q ε c : ℝ} {S T P : ℝ → ℝ}
variable {n i j m : ℕ} {M : Mesh a b n} {H : Branch p a b}

def rising (M : Mesh a b n) (P : ℝ → ℝ) :=
  ∀ i < n, P (M.edge i) < P (M.edge (i+1))

theorem rise_edges (hr : rising M P) (hi : i ≤ j) (hj : j ≤ n) :
    P (M.edge i) ≤ P (M.edge j) := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (hr _ (by omega)).le

theorem rise_on_cell (ha : M.affine P) (hr : rising M P) (hi : i < n) :
    StrictMonoOn P (M.cell i) := by
  intro x hx y hy hxy
  rw [affine_mesh ha hi hx,affine_mesh ha hi hy]
  exact V13.Inverse.strict_secant (M.inc i hi) (hr i hi) hxy

theorem rise_on_mesh (ha : M.affine P) (hr : rising M P) : StrictMonoOn P (Icc a b) := by
  intro x hx y hy hxy
  obtain ⟨i,hi,hxi⟩ := M.cover hx
  obtain ⟨j,hj,hyj⟩ := M.cover hy
  have h1 := rise_on_cell ha hr hi
  have h2 := rise_on_cell ha hr hj
  have h3 := (right_mem_Icc.mpr (M.inc i hi).le : M.edge (i+1) ∈ M.cell i)
  have h4 := (left_mem_Icc.mpr (M.inc j hj).le : M.edge j ∈ M.cell j)
  rcases lt_trichotomy i j with hij|hij|hij
  · have he := rise_edges hr hij hj.le
    rcases hxi.2.eq_or_lt with hh|hh
    · rw [hh] at hxy ⊢
      rcases (show i+1 ≤ j from hij).eq_or_lt with he'|he'
      · rw [he'] at hxy ⊢
        exact h2 h4 hyj hxy
      exact (hr (i+1) (he'.trans hj)).trans_le
        ((rise_edges hr he' hj.le).trans (h2.monotoneOn h4 hyj hyj.1))
    exact (h1 hxi h3 hh).trans_le (he.trans (h2.monotoneOn h4 hyj hyj.1))
  · subst j
    exact h1 hxi hyj hxy
  · exact (not_le.mpr hxy (hyj.2.trans ((M.ordered hij hi.le).trans hxi.1))).elim

def clampPanel (a b : ℝ) (P : ℝ → ℝ) (x : ℝ) := P (max a (min b x))

theorem clamp_on (P : ℝ → ℝ) (hx : x ∈ Icc a b) : clampPanel a b P x = P x := by
  rw [clampPanel,min_eq_right hx.2,max_eq_right hx.1]

theorem clamp_mem (hab : a ≤ b) (x : ℝ) : max a (min b x) ∈ Icc a b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

end Wits.Gaussian.V14

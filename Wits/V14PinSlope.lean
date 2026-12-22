/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14MeshPanel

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

theorem mesh_floor (H : Branch p a b) :
    ∃ c > 0, ∀ {m : ℕ} {M : Mesh a b m}, H.graded M → ∀ i < m,
      c/(m:ℝ) ≤ M.width i := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr H.ab.le) H.dens_cont
  have hr := H.dens_pos u hu
  refine ⟨1/H.ρ u,by positivity,?_⟩
  intro m M hg i hi
  have hh := intervalIntegral.integral_mono_on (M.inc _ hi).le
    (M.cell_ii hi H.dens_cont) (intervalIntegrable_const (c := H.ρ u))
    (fun x hx => hm (M.subset hi hx))
  rw [hg i hi,intervalIntegral.integral_const,smul_eq_mul,← Mesh.width] at hh
  rw [div_right_comm]
  exact (div_le_iff₀ hr).mpr hh

theorem derivative_floor (H : Branch p a b) :
    ∃ c > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
      c*(y-x) ≤ H.T y-H.T x := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr H.ab.le) H.dc
  refine ⟨H.d u,H.positive _ hu,?_⟩
  intro x hx y hy hxy
  have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hd (v) (hv : v ∈ Ioo x y) : HasDerivAt H.T (H.d v) v :=
    (H.first v (hs (Ioo_subset_Icc_self hv))).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds hv.1 hv.2) (Ioo_subset_Icc_self.trans hs))
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope H.T H.d hxy (H.cont.mono hs) hd
  exact (le_div_iff₀ (sub_pos.mpr hxy)).mp
    ((hm (hs (Ioo_subset_Icc_self hv))).trans_eq he)

theorem node_floor (H : Branch p a b) :
    ∃ c > 0, ∀ {m : ℕ} {M : Mesh a b m}, H.graded M → ∀ i < m,
      c/(m:ℝ) ≤ H.T (M.edge (i+1))-H.T (M.edge i) := by
  obtain ⟨d,hd,hD⟩ := derivative_floor H
  obtain ⟨r,hr,hR⟩ := mesh_floor H
  refine ⟨d*r,mul_pos hd hr,?_⟩
  intro m M hg i hi
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (hR hg i hi) hd.le).trans
    (hD _ (M.node hi.le) _ (M.node hi) (M.inc i hi))

end Wits.Gaussian.V14

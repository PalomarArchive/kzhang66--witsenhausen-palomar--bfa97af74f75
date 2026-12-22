/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14BranchDensity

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

open Fine

theorem branch_budget (ht : T ∈ p.canonical) (hab : a < b) (hk : Icc a b ⊆ clear T)
    (hq : active p T a b < q) :
    ∃ H : Branch p a b, H.T = T ∧ (∫ x in Icc a b, H.coeff x) < q^5/720 := by
  obtain ⟨hc,hp,hi⟩ := filled_density ht hab hk hq
  obtain ⟨H,hT,hρ,hd,hQ⟩ := branch_from_clear ht hab hk hc hp hi
  have hq' := (active_nn ht a b).trans_lt hq
  have he : 0 < fill p T a b q := div_pos (sub_pos.mpr hq) (sub_pos.mpr hab)
  have hj := ((finite_weight ht).1.integrableOn (s := Icc a b)).mul_const (q^4)
  have hl : (∫ x in Icc a b, H.coeff x) ≤
      (∫ x in Icc a b, V13.Design.Mesh.weight p T x * q^4 / 720) := by
    apply integral_mono_ae (H.cc.integrableOn_compact isCompact_Icc) (hj.div_const 720)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have h1 := fifth_density (weight_regular p (hk hx)).1 he hq'
    have h2 : V13.Design.Mesh.weight p T x ^ 5 = intensity p T x :=
      fifth_root_of_profile (intensity_nn p (hk hx))
    rw [h2] at h1
    change H.coeff x ≤ _
    unfold Branch.coeff Branch.w
    rw [hd,hQ,hρ,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h1 (by norm_num : (0:ℝ) ≤ 720)
  refine ⟨H,hT,hl.trans_lt ?_⟩
  rw [integral_div,integral_mul_const,integral_Icc_eq_integral_Ioc,pow_succ' q 4]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hq (pow_pos hq' 4)) (by norm_num)

theorem regular_panel (ht : T ∈ p.canonical) (hab : a < b) (hk : Icc a b ⊆ clear T)
    (hq : active p T a b < q) :
    ∀ᶠ n : ℕ in atTop, ∃ S C, Panel a b (T a) (T b) S C ∧ C.card+1 ≤ n ∧
      (n:ℝ)^4*(∫ x in Ioc a b, panelLoss p T T S x) < q^5/720 := by
  obtain ⟨H,hT,hh⟩ := branch_budget ht hab hk hq
  exact hT ▸ fixed_branch H hh

end Wits.Gaussian.V14

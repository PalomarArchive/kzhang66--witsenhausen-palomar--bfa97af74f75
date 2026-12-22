/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14PieceBound

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search V13.Design
variable {p : Parameters} {T S H : ℝ → ℝ} {K : Set ℝ}
variable {a b t w ε δ : ℝ} {C : Finset ℝ}
variable {α x : ℝ} {I : Set ℝ}
open V13.Design.Mesh
variable {U Hs : ℕ → ℝ → ℝ} {D : ℕ → Finset ℝ} {F : ℝ → ℝ}

theorem wide_power (hs : shortBound p T S K ε δ) (hc : 0 ≤ cellRate p T K ε)
    (hf : affineAway S C) (hi : Integrable (lost p S))
    (hab : a < b) (hk : Icc a b ⊆ K) (hδ : 0 < δ) {N : ℕ} (hn : 0 < N)
    (hl : b-a ≤ N * δ) :
    cellRate p T K ε * (b-a)^5 / (((inside C a b).card:ℝ)+N)^4 ≤
      ∫ x in Ioc a b, lost p S x := by
  have hpos : 0 < ((inside C a b).card:ℝ)+(N:ℝ) := by positivity
  rw [mul_div_assoc,← tangent_at_mean hpos]
  exact wide_tangent hs hc hf hi (div_nonneg (sub_nonneg.mpr hab.le) hpos.le) hab hk hδ N hl

theorem integrated_rate {L : ℝ} (hab : a < b) (hi : Integrable F)
    (hh : ∀ x ∈ Ioc a b, 0 ≤ F x ∧ F x ≤ L)
    (hm : L^5 ≤ 720 * cellRate p T K ε) :
    0 ≤ (∫ x in Ioc a b, F x) ∧
    (∫ x in Ioc a b, F x)^5 ≤ 720 * cellRate p T K ε * (b-a)^5 := by
  have h0 : 0 ≤ ∫ x in Ioc a b, F x :=
    setIntegral_nonneg measurableSet_Ioc (fun x hx => (hh x hx).1)
  have h1 : (∫ x in Ioc a b, F x) ≤ L*(b-a) := by
    have hu : (∫ x in Ioc a b, F x) ≤ ∫ _ in Ioc a b, L :=
      setIntegral_mono_on hi.integrableOn ((integrableOn_const (ne_of_lt measure_Ioc_lt_top)))
        measurableSet_Ioc (fun x hx => (hh x hx).2)
    rwa [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab.le),
      smul_eq_mul,mul_comm] at hu
  refine ⟨h0,(pow_le_pow_left₀ h0 h1 5).trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hm (pow_nonneg (sub_nonneg.mpr hab.le) _)

theorem PieceSequence.regular (s : PieceSequence p T U Hs D) (hab : a < b)
    (hr : Icc a b ⊆ clear T) (hq : 0 < curvatureFloor T (Icc a b))
    (he : ε ∈ Ioo (0:ℝ) 1) {L : ℝ} (hi : Integrable F)
    (hh : ∀ x ∈ Ioc a b, 0 ≤ F x ∧ F x ≤ L)
    (hm : L^5 ≤ 720 * cellRate p T (Icc a b) ε) : pieceBound p U D F a b := by
  have hne := nonempty_Icc.mpr hab.le
  obtain ⟨δ,hδ,hd⟩ := s.bound _ isCompact_Icc hne isPreconnected_Icc hr hq ε he
  obtain ⟨N,hN⟩ := exists_nat_gt ((b-a)/δ)
  have hpos : 0 < N := by
    exact_mod_cast (div_pos (sub_pos.mpr hab) hδ).trans hN
  have hl := ((div_lt_iff₀ hδ).mp hN).le
  obtain ⟨hz,hu⟩ := integrated_rate hab hi hh hm
  have hc := rate_nn p hne hr he
  refine ⟨N,?_⟩
  filter_upwards [hd,s.off] with n hn hf
  intro w hw
  have ht := wide_power hn hc hf (s.gap n).1 hab (Subset.refl _) hδ hpos hl
  have hden : 0 < ((inside (D n) a b).card:ℝ)+(N:ℝ) := by positivity
  refine (tangent_le hw hz hden).trans ((div_le_div_of_nonneg_right hu
    (pow_nonneg hden.le 4)).trans ?_)
  rw [mul_assoc (720:ℝ),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

end Wits.Gaussian.V14

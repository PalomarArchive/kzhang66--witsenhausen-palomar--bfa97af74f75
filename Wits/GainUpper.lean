/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainLower

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
open Ramp Search
variable {p : Parameters} {T : ℝ → ℝ}

def scaled (p : Parameters) (L : ℝ) := L*(best p L - p.optimum)
def minimal (p : Parameters) (T : ℝ → ℝ) := T ∈ p.canonical ∧
  ∀ U ∈ p.canonical, coeff p T ≤ coeff p U

theorem canonical_exists (p : Parameters) : p.canonical.Nonempty := by
  obtain ⟨T,h⟩ := Trace.pair_exists p
  exact ⟨T,h.1,h.2.1,h.2.2.1⟩

theorem lower_cost (p : Parameters) (L : ℝ) : p.optimum ∈ lowerBounds (costs p L) := by
  rintro _ ⟨S,h,ha,_,rfl⟩
  exact cost_lower p.Kpos ha

theorem upper (ht : T ∈ p.canonical) {b : ℝ} (hb : coeff p T < b) :
    ∀ᶠ L : ℝ in atTop, scaled p L < b := by
  have hi : Tendsto (fun L : ℝ => L-1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro y
    filter_upwards [eventually_ge_atTop (y+1)] with L hL
    linarith
  have h1 := (hi.const_div_atTop 1).const_add 1
  have hh := h1.mul ((ramp_limit ht).comp hi)
  rw [add_zero,one_mul] at hh
  filter_upwards [hh.eventually_lt_const hb,eventually_gt_atTop (3:ℝ)] with L hl hL
  have h2 : 2 < L-1 := by linarith
  have ha := ramp_admissible ht h2
  have hg : gain L (S T (L-1)) := Target.gain_forward (fun x y => (target ht).lipschitz h2 y x)
  have hm : best p L ≤ p.cost (S T (L-1)) (p.fit T) :=
    csInf_le ⟨_,lower_cost p L⟩ ⟨_,_,ha,hg,rfl⟩
  have h3 := mul_le_mul_of_nonneg_left (sub_le_sub hm (le_refl p.optimum)) (by linarith : 0 ≤ L)
  change (1+1/(L-1))*((L-1)*(p.cost (S T (L-1)) (p.fit T)-p.optimum)) < b at hl
  rw [← mul_assoc,show (1+1/(L-1))*(L-1) = L by
    field_simp [show L-1 ≠ 0 by linarith]
    ring] at hl
  exact h3.trans_lt hl

theorem competitor (p : Parameters) {L : ℝ} (hl : 1 ≤ L) (n : ℕ) :
    ∃ S h, Admissible p.source S h ∧ gain L S ∧
      L*(p.cost S h-p.optimum) < scaled p L + η n := by
  have hp : 0 < L := by linarith
  have he : best p L < best p L+η n/L := lt_add_of_pos_right _ (div_pos (eta_pos n) hp)
  obtain ⟨c,⟨S,h,ha,hg,hc⟩,hd⟩ := exists_lt_of_csInf_lt (populated p hp.le) he
  refine ⟨S,h,ha,hg,?_⟩
  have hd' := (lt_div_iff₀ hp).mp (show c-best p L < η n/L by linarith)
  rw [hc,scaled]
  linarith

theorem close_optimum {U H : ℕ → ℝ → ℝ} {L : ℕ → ℝ}
    (ha : ∀ n, Admissible p.source (U n) (H n))
    (hl : Tendsto L atTop atTop) {C : ℝ}
    (hb : ∀ᶠ n in atTop, L n*(p.cost (U n) (H n)-p.optimum) ≤ C) :
    Tendsto (fun n => p.cost (U n) (H n)) atTop (𝓝 p.optimum) := by
  have hh := (hl.const_div_atTop C).const_add p.optimum
  rw [add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun n => cost_lower p.Kpos (ha n))
  filter_upwards [hb,hl.eventually (eventually_gt_atTop (0:ℝ))] with n hn hn'
  change p.cost (U n) (H n) ≤ p.optimum + C/L n
  linarith only [(le_div_iff₀' hn').mpr hn]

end Wits.Gaussian.Gain

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14JumpRoots

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.Inverse
variable {p : Parameters} {q r x y t L M : ℝ} {g A B : ℝ → ℝ}
variable {z w u v : ℂ}
open V13.Refit
variable {a b d : ℝ}
open V13.Knots

def logJump (p : Parameters) (q r : ℝ) :=
  Real.log (2*diskMax p q (rad p q+2*jumpRadius p q r)) / Real.log 2

theorem jump_subset (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    (hr : 0 ≤ r) (s : Finset ℝ) (hs : (s : Set ℝ) ⊆ discontinuities B r) :
    (s.card:ℝ) ≤ logJump p q r := by
  obtain ⟨x,hx,hc⟩ := peak h hm
  obtain ⟨hf,he,hb⟩ := equation_D3 h hm
  have hq := (Real.sqrt_nonneg _).trans hm
  have hx' : ‖(x:ℂ)‖ ≤ rad p q := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr hx
  have hall (i : ℝ) : ∃ v, i ∈ s → state p B v = i ∧ deriv (coord p A) v = 0 := by
    by_cases hi : i ∈ s
    · obtain ⟨v,_,hv⟩ := jump_root h (hs hi).2
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun hh => (hi hh).elim⟩
  choose v hv using hall
  have hi : InjOn (fun i => (v i:ℂ)) (s : Set ℝ) := by
    intro i hi j hj hh
    change (v i:ℂ) = (v j:ℂ) at hh
    exact (hv i hi).1.symm.trans ((congrArg (state p B) (Complex.ofReal_injective hh)).trans
      (hv j hj).1)
  refine disk_log_bound (c := (x:ℂ)) s _ hi (jump_radius p hq hr) hf ?_ ?_ ?_
  · rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact hc.trans (le_abs_self _)
  · intro z hz
    refine hb _ _ ?_
    have he' := dist_triangle z (x:ℂ) 0
    rw [dist_zero_right,dist_zero_right,Metric.mem_sphere.mp hz] at he'
    linarith
  · intro i hi
    obtain ⟨hi',hv'⟩ := hv i hi
    constructor
    · have h1 := state_cap h hm (v i)
      rw [hi'] at h1
      have h2 : |i| ≤ r := abs_le.mpr (hs hi).1
      rw [dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real,Real.norm_eq_abs]
      unfold jumpRadius
      linarith
    · rw [he,hv',Complex.ofReal_zero]

theorem jumps_bounded (h : Response p A B) (hm : Real.sqrt (∫ x, A x^2 ∂p.source) ≤ q)
    (hr : 0 ≤ r) :
    (discontinuities B r).Finite ∧ ((discontinuities B r).ncard:ℝ) ≤ logJump p q r := by
  have hf : (discontinuities B r).Finite := by
    by_contra hn
    obtain ⟨n,hn'⟩ := exists_nat_gt (logJump p q r)
    obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hn n
    exact (not_le.mpr hn') (hc ▸ jump_subset h hm hr s hs)
  have ht := jump_subset h hm hr hf.toFinset (by rw [hf.coe_toFinset])
  rw [← ncard_coe_finset,hf.coe_toFinset] at ht
  exact ⟨hf,ht⟩

end Wits.Gaussian.V14

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Disk

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open scoped ComplexConjugate
variable {a b c u z : ℂ} {r M : ℝ} {f : ℂ → ℂ}

theorem disk_zeros {ι : Type} (s : Finset ι) (v : ι → ℂ)
    (hv : Set.InjOn v (s : Set ι)) (hr : 0 < r)
    (hf : Differentiable ℂ f) (hh : ∀ z ∈ Metric.sphere c r, ‖f z‖ ≤ M)
    (hs : ∀ i ∈ s, dist (v i) c ≤ r/2 ∧ f (v i) = 0) :
    (2:ℝ)^s.card * ‖f c‖ ≤ M := by
  classical
  induction s using Finset.induction_on generalizing f M with
  | empty => simpa using center_bound hf hr hh
  | @insert i s hi ih =>
    obtain ⟨h1,h2⟩ := hs i (Finset.mem_insert_self _ _)
    let g := peel f c (v i) r
    have hg (z) (hz : z ∈ Metric.sphere c r) : ‖g z‖ ≤ r*M := by
      rw [show ‖g z‖ = _ from peel_sphere h2 hz]
      exact mul_le_mul_of_nonneg_left (hh _ hz) hr.le
    have hin : (s : Set ι) ⊆ (↑(insert i s) : Set ι) := fun _ h => Finset.mem_insert_of_mem h
    have ht (j) (hj : j ∈ s) : dist (v j) c ≤ r/2 ∧ g (v j) = 0 := by
      obtain ⟨h3,h4⟩ := hs j (hin hj)
      have h5 : v j ≠ v i := fun he => hi
        (hv (hin hj) (Finset.mem_insert_self _ _) he ▸ hj)
      have h6 := zero_dslope h2 (v j)
      rw [h4] at h6
      exact ⟨h3,mul_eq_zero_of_left ((mul_eq_zero.mp h6).resolve_left
        (sub_ne_zero.mpr h5)) _⟩
    have hi' := ih (hv.mono hin) (peel_entire hf c (v i) r) hg ht
    rw [Finset.card_insert_of_notMem hi,pow_succ]
    apply le_of_mul_le_mul_left _ hr
    refine le_trans ?_ hi'
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (peel_center h2 hr h1) (by positivity : 0 ≤ (2:ℝ)^s.card))

theorem disk_log_bound {ι : Type} (s : Finset ι) (v : ι → ℂ)
    (hv : Set.InjOn v (s : Set ι)) (hr : 0 < r)
    (hf : Differentiable ℂ f) (hc : 1/2 ≤ ‖f c‖)
    (hh : ∀ z ∈ Metric.sphere c (2*r), ‖f z‖ ≤ M)
    (hs : ∀ i ∈ s, dist (v i) c ≤ r ∧ f (v i) = 0) :
    (s.card : ℝ) ≤ Real.log (2*M) / Real.log 2 := by
  have h := disk_zeros s v hv (mul_pos zero_lt_two hr) hf hh (by simpa using hs)
  have h1 : (2:ℝ)^s.card ≤ 2*M := by
    linarith only [h,mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (2:ℝ)^s.card)]
  have h2 := Real.log_le_log (by positivity) h1
  rwa [Real.log_pow,← le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))] at h2

end Wits.Gaussian.V14

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionCost
public import Wits.ResolutionLocal

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

variable {p : Parameters} {T U : ℝ → ℝ} {N i : ℕ} {x : ℝ}
def limit (p : Parameters) (N : ℕ) := 2*p.σ*(edge N + 1)
def trim (p : Parameters) (N : ℕ) (T : ℝ → ℝ) (x : ℝ) :=
  Uniform.clip (limit p N) (scaled p T x)
theorem scaled_mono (ht : T ∈ p.canonical) : Monotone (scaled p T) :=
  fun _ _ h => (Gain.target ht).inc.monotone (mul_le_mul_of_nonneg_left h p.hs.le)
theorem trim_mono (ht : T ∈ p.canonical) (N : ℕ) : Monotone (trim p N T) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl (scaled_mono ht h))
theorem trim_cap (p : Parameters) (N : ℕ) (T : ℝ → ℝ) (x : ℝ) : |trim p N T x| ≤ limit p N :=
  Uniform.clip_bd (by have := p.hs;unfold limit edge;positivity) _
theorem scaled_envelope (ht : T ∈ p.canonical) (x : ℝ) :
    |scaled p T x| ≤ 2*p.σ*(|x|+1) := by
  have hh := (Remote.canonical_policy ht).sig (p.σ*x)
  rw [abs_mul,abs_of_pos p.hs] at hh
  unfold scaled;linarith
theorem trim_error (ht : T ∈ p.canonical) (hN : 2 ≤ N) (hi : i < N) (hx : x ∈ cell N i) :
    (x-avg N i)*(scaled p T x-trim p N T x) ≤ 2*p.σ*spill (edge N) x := by
  rw [spill_eq (edge_rules hN).1]
  have hs := p.hs
  have hb := (edge_rules hN).1
  have hl : 0 ≤ limit p N := by unfold limit;positivity
  obtain ⟨h1,h2⟩ := abs_le.mp (scaled_envelope ht x)
  rcases le_total |x| (edge N) with h|h
  · have h0 : |scaled p T x| ≤ limit p N := (scaled_envelope ht x).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left h 1) (by positivity))
    rw [trim,Uniform.clip,min_eq_right (abs_le.mp h0).2,max_eq_right (abs_le.mp h0).1,sub_self,mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (abs_nonneg x) (le_max_left _ _))
  have he : |scaled p T x-trim p N T x| ≤ 2*p.σ*(|x|-edge N) := by
    have hp : 0 ≤ 2*p.σ*(|x|-edge N) := by exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
    unfold trim Uniform.clip
    rcases le_total (scaled p T x) (limit p N) with hv|hv
    · rw [min_eq_right hv]
      rcases le_total (-limit p N) (scaled p T x) with hu|hu
      · rw [max_eq_right hu,sub_self,abs_zero];exact hp
      rw [max_eq_left hu,abs_of_nonpos (sub_nonpos.mpr hu)]
      unfold limit;linarith
    rw [min_eq_left hv,max_eq_right (by linarith : -(limit p N) ≤ limit p N),
        abs_of_nonneg (sub_nonneg.mpr hv)]
    unfold limit;linarith
  apply (le_abs_self _).trans
  rw [abs_mul,max_eq_right (sub_nonneg.mpr h),mul_left_comm (2*p.σ)]
  exact mul_le_mul (tail_dist hN hi hx h) he (abs_nonneg _) (abs_nonneg _)

def averaged (p : Parameters) (N : ℕ) (T : ℝ → ℝ) :=
  policy p N (fun i => scaled p T (avg N i))

theorem avg_feasible (ht : T ∈ p.canonical) (hn : 0 < N) :
    Admissible p.source (averaged p N T) (p.fit T) := by
  refine admissible_levels ht (policy_mono ?_ p hn) (policy_levels p _ hn)
  exact fun _ _ h hj => scaled_mono ht (avg_order h hj)

theorem trimmed_bound (ht : T ∈ p.canonical) (hN : 2 ≤ N) :
    (∫ x, loss p T (averaged p N T) x - 2*p.σ*spill (edge N) x ∂noise) ≤ limit p N /N := by
  obtain ⟨hi,_⟩ := loss_formula ht (avg_feasible ht (by omega : 0 < N))
  have hg : Integrable (fun x => loss p T (averaged p N T) x - 2*p.σ*spill (edge N) x) noise :=
    hi.sub ((spill_bound hN).1.const_mul _)
  apply compact_price hN hg (trim_mono ht N) (trim_cap _ _ _)
  intro i h
  refine ⟨scaled p T (avg N i),?_⟩
  intro x hx
  have he : averaged p N T (p.σ*x) = T (p.σ*avg N i) := by
    rw [averaged,policy_read,in_cell.mp hx];rfl
  linarith only [loss_bound ht he,trim_error ht hN h hx]

end Wits.Gaussian.Resolution

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionScale

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

variable {p : Parameters} {T : ℝ → ℝ} {N : ℕ}
def free (p : Parameters) (N : ℕ) (T : ℝ → ℝ) (x : ℝ) :=
  policy p N (fun i => scaled p T (s*anchor N i)) (x/s)

theorem free_levels (p : Parameters) (T : ℝ → ℝ) (hN : 0 < N) : levels N (free p N T) := by
  obtain ⟨A,ha,h⟩ := policy_levels p (fun i => scaled p T (s*anchor N i)) hN
  exact ⟨A,ha,fun x => h (x/s)⟩
theorem free_admissible (ht : T ∈ p.canonical) (hN : 0 < N) :
    Admissible p.source (free p N T) (p.fit T) := by
  refine admissible_levels ht ?_ (free_levels p T hN)
  have ho : Monotone (policy p N (fun i => scaled p T (s*anchor N i))) :=
    policy_mono (fun _ _ h hj => scaled_mono ht (mul_le_mul_of_nonneg_left (anchor_order h hj) sp.le)) p hN
  exact fun _ _ h => ho (div_le_div_of_nonneg_right h sp.le)

theorem free_read (p : Parameters) (T : ℝ → ℝ) {i : ℕ} {x : ℝ} (hx : x ∈ cell N i) :
    free p N T (p.σ*(s*x)) = T (p.σ*(s*anchor N i)) := by
  rw [free,show p.σ*(s*x)/s = p.σ*x by have := sp;field_simp;,policy_read,in_cell.mp hx]
  rfl

theorem summed_variation (p : Parameters) (T : ℝ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, span p T N i) ≤ 2*box p := by
  unfold span
  rw [Finset.sum_range_sub]
  linarith only [(edge_bounds (coord_bd p T) N N).2,(edge_bounds (coord_bd p T) N 0).1]

theorem free_cap (ht : T ∈ p.canonical) (hN : 0 < N) :
    (∫ x, loss p T (free p N T) x ∂noise) ≤
      3/unitFactor^2 * (2*box p) * (1/(2*(N:ℝ)^2)) := by
  obtain ⟨hi,he⟩ := rescale (loss_formula ht (free_admissible ht hN)).1
  rw [← he,cell_sum hN hi]
  let M := fun i => 3/unitFactor^2*span p T N i
  let d := 1/(2*(N:ℝ)^2)
  have hc (i) (h : i ∈ Finset.range N) :
      (∫ x in cell N i, loss p T (free p N T) (s*x)*ratio x ∂noise) ≤ M i*d := by
    have hi' := Finset.mem_range.mp h
    obtain ⟨hf,hg⟩ := cover_mean hi' (N*F (anchor N i)-i)
    apply le_trans (setIntegral_mono_on hi.integrableOn (hf.const_mul (M i)).integrableOn
      (cell_meas N i) (fun x hx => point_cap ht hi' hx (free_read _ _ hx)))
    rw [integral_const_mul,hg]
  apply (Finset.sum_le_sum hc).trans
  unfold M d
  rw [← Finset.sum_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (summed_variation _ _ _) (by positivity)) (by positivity)

theorem numeric : 6*(2*unitFactor+s)/unitFactor^2 < 96 := by
  have hs : Real.sqrt (3*Real.pi/2) = s*Real.sqrt (2*Real.pi)/2 := by
    have := sp
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),div_pow,mul_pow,s_sq,Real.sq_sqrt (by positivity)]
    ring
  have h := Cells.numerical_upper
  rw [hs] at h
  unfold unitFactor
  convert h using 1
  field_simp
  ring

theorem free_cost (ht : T ∈ p.canonical) (hN : 0 < N) :
    p.cost (free p N T) (p.fit T)-p.optimum < 96*p.k^2*p.σ^2/(N:ℝ)^2 := by
  have hk := p.Kpos
  have hs := p.hs
  have hb := free_cap ht hN
  rw [(loss_formula ht (free_admissible ht hN)).2,div_le_iff₀ (by positivity)] at hb
  apply hb.trans_lt
  apply lt_of_eq_of_lt _ (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right numeric hk) (sq_pos_of_pos hs))
    (by positivity : 0 < (N:ℝ)^2))
  unfold box;ring

theorem eq_finite_upper (p : Parameters) (hN : 1 ≤ N) :
    p.JN N-p.optimum < 96*p.k^2*p.σ^2/(N:ℝ)^2 := by
  obtain ⟨T,ht⟩ := Gain.canonical_exists p
  apply lt_of_le_of_lt _ (free_cost ht hN)
  apply sub_le_sub _ le_rfl
  apply csInf_le
  · refine ⟨p.optimum,?_⟩
    rintro _ ⟨S,h,ha,_,rfl⟩
    exact cost_lower p.Kpos ha
  exact ⟨_,_,free_admissible ht hN,free_levels _ _ hN,rfl⟩

end Wits.Gaussian.Resolution

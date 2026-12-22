/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionTrim

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

variable {p : Parameters} {T S h : ℝ → ℝ} {N : ℕ} {z : ℝ}
def fixed (p : Parameters) (N : ℕ) (S : ℝ → ℝ) :=
  Monotone S ∧ ∀ x y : ℝ, rank N (x/p.σ) = rank N (y/p.σ) → S x = S y
def amounts (p : Parameters) (N : ℕ) := {c | ∃ S h, Admissible p.source S h ∧
  fixed p N S ∧ p.cost S h = c}
def equalBest (p : Parameters) (N : ℕ) := sInf (amounts p N)

theorem quantile (hN : 2 ≤ N) :
    ∃ z, 0 ≤ z ∧ z ≤ edge N ∧ TableBound.Q z = 1/(N:ℝ) := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  obtain ⟨x,hx⟩ := F_surj (by positivity : (0:ℝ) < 1/(N:ℝ))
    ((div_lt_iff₀ hp).mpr (by linarith))
  have h1 : x ≤ 0 := by
    rw [← F_strict.le_iff_le,F_zero,hx,div_le_iff₀ hp];linarith
  have h2 : -edge N ≤ x := by
    rw [← F_strict.le_iff_le,F_flip,hx,le_div_iff₀ hp]
    linarith only [q_edge hN]
  exact ⟨-x,by linarith,by linarith,by rw [TableBound.Q_neg];exact hx⟩

theorem lower_equal (p : Parameters) (hN : 2 ≤ N) (hz : 0 ≤ z) (hQ : TableBound.Q z = 1/(N:ℝ)) :
    Real.exp (-3/2)*p.k^2*p.σ^2/(36*N*(1+z)^2*(1+(13+196*p.σ^2*(1+z)^2)/p.k^2)) ≤
      equalBest p N - p.optimum := by
  have hn : 0 < N := by omega
  have hp : (0:ℝ) < N := by positivity
  rw [le_sub_iff_add_le]
  apply le_csInf
  · exact ⟨_,_,_,p.zero_policy.1,⟨monotone_const,fun _ _ _ => rfl⟩,rfl⟩
  rintro _ ⟨S,h,ha,hs,rfl⟩
  have hh (x : ℝ) (hx : p.σ*z < x) : rank N (x/p.σ) = N-1 := by
    have hh := F_strict ((lt_div_iff₀ p.hs).mpr (by rwa [mul_comm]))
    rw [F,hQ] at hh
    have he := mul_lt_mul_of_pos_left hh hp
    rw [mul_sub,mul_one,mul_one_div_cancel hp.ne'] at he
    apply (show rank N (x/p.σ) ≤ N-1 from Nat.le_sub_one_of_lt (rank_lt hn _)).antisymm
    apply Nat.le_floor
    rw [Nat.cast_sub hn,Nat.cast_one]
    exact he.le
  apply le_sub_iff_add_le.mp (outer_floor ha hz hn hQ (v := S (p.σ*z+1)) ?_)
  intro x hx
  exact hs.2 _ _ ((hh x hx).trans (hh _ (lt_add_one _)).symm)

theorem averaged_cost (ht : T ∈ p.canonical) (hN : 2 ≤ N) :
    p.cost (averaged p N T) (p.fit T) - p.optimum ≤
      4*p.k^2*p.σ^2/N*(edge N+1+(edge N)⁻¹) := by
  have hn : 0 < N := by omega
  have hs := p.hs
  have hk := p.Kpos
  obtain ⟨hi,he⟩ := loss_formula ht (avg_feasible ht hn)
  obtain ⟨hi',hf⟩ := spill_bound hN
  have hh := trimmed_bound ht hN
  rw [integral_sub hi (hi'.const_mul _),integral_const_mul,he] at hh
  have h1 := (div_le_iff₀ (by positivity : 0 < 2*p.k^2*p.σ)).mp (sub_le_iff_le_add.mp hh)
  apply h1.trans
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2*p.σ)) _) (by positivity))
  unfold limit;apply le_of_eq;ring

theorem upper_equal (p : Parameters) (hN : 2 ≤ N) :
    equalBest p N-p.optimum ≤ 4*p.k^2*p.σ^2/N*(edge N+1+(edge N)⁻¹) := by
  obtain ⟨T,ht⟩ := Gain.canonical_exists p
  have hn : 0 < N := by omega
  apply le_trans _ (averaged_cost ht hN)
  apply sub_le_sub _ le_rfl
  apply csInf_le
  · refine ⟨p.optimum,?_⟩
    rintro _ ⟨S,h,ha,_,rfl⟩
    exact cost_lower p.Kpos ha
  refine ⟨_,_,avg_feasible ht hn,⟨?_,?_⟩,rfl⟩
  · exact policy_mono (fun _ _ h hj => scaled_mono ht (avg_order h hj)) p hn
  intro x y he
  simp only [averaged,policy,he]

end Wits.Gaussian.Resolution

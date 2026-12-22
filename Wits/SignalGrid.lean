/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StateModulus

@[expose] public section
/- Appendix C: finite signal grids, including the origin and endpoints.
   Estimates can be replaced by any rational enclosures with the given
   accuracy. No regularity or convexity of the table risk is assumed. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Cutoff
open Grid Search
set_option maxHeartbeats 950000

def nodes (m n : ℕ) := (Finset.Icc (-(edge m n)) (edge m n)).image (fun j => node n j/2)
theorem nodes_zero (m n : ℕ) : (0:ℚ) ∈ nodes m n := by
  have h : 0 ≤ edge m n := by unfold edge; positivity
  exact Finset.mem_image.mpr ⟨0,Finset.mem_Icc.mpr ⟨neg_nonpos.mpr h,h⟩,by simp [node]⟩

theorem endpoints (m n : ℕ) : (-(m:ℚ)/2) ∈ nodes m n ∧ (m:ℚ)/2 ∈ nodes m n := by
  have h : 0 ≤ edge m n := by unfold edge; positivity
  have he : node n (edge m n) = m := by
    unfold node edge
    push_cast
    exact mul_div_cancel_right₀ _ (by positivity)
  exact ⟨Finset.mem_image.mpr ⟨-edge m n, Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,
    by rw [show node n (-edge m n) = -node n (edge m n) by simp [node,neg_div],he]⟩,
    Finset.mem_image.mpr ⟨edge m n,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,by rw [he]⟩⟩

theorem nodes_bound {m n : ℕ} {v : ℚ} (hv : v ∈ nodes m n) : |(v:ℝ)| ≤ (m:ℝ)/2 := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
  have h : |(j:ℝ)| ≤ (edge m n:ℝ) := by exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hj)
  rw [edge_cast] at h
  have hp : 0 < (n:ℝ)+1 := by positivity
  unfold node
  push_cast
  rw [abs_div,abs_div,abs_of_pos hp,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr h) (by norm_num)

theorem nodes_cover {m : ℕ} (n : ℕ) {v : ℝ} (hv : |v| ≤ (m:ℝ)/2) :
    ∃ g ∈ nodes m n, |(g:ℝ)-v| ≤ mesh n / 2 := by
  have h : |2*v| ≤ m := by rw [abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))];linarith
  by_cases ht : 2*v = m
  · refine ⟨_,(endpoints m n).2,?_⟩
    push_cast
    rw [show (m:ℝ)/2 = v by linarith,sub_self,abs_zero]
    unfold mesh;positivity
  have he := (cell_test m n (2*v)).mpr ⟨(abs_le.mp h).1,lt_of_le_of_ne (abs_le.mp h).2 ht⟩
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp he
  refine ⟨down n (2*v)/2,Finset.mem_image.mpr ⟨_,Finset.mem_Icc.mpr ⟨hl,hu.le⟩,rfl⟩,?_⟩
  push_cast
  have hg := down_error n (2*v)
  rw [abs_le] at hg ⊢
  constructor <;> linarith [hg.1,hg.2]

theorem rational_min {m : ℕ} (n : ℕ) (F : ℚ → ℝ) {τ : ℝ} (ht : 0 < τ) :
    ∃ (f : ℚ → ℚ) (b : ℚ), b ∈ nodes m n ∧
      (∀ v ∈ nodes m n, |(f v:ℝ)-F v| ≤ τ) ∧ (∀ v ∈ nodes m n, f b ≤ f v) := by
  obtain ⟨i,hi⟩ := (mesh_zero.eventually (ge_mem_nhds ht)).exists
  let f := fun v => down i (F v)
  obtain ⟨b,hb,hmin⟩ := (nodes m n).exists_min_image f ⟨_,nodes_zero _ _⟩
  exact ⟨f,b,hb,fun _ _ => (down_error _ _).trans hi,hmin⟩

theorem state_estimate {m N : ℕ} {K σ τ : ℝ} {d : ℝ → ℝ} {r : Bits}
    (hk : 0 ≤ K) (hs : 0 < σ) (ho : Observation σ m N τ r d)
    {c x v a : ℝ} (hc : |c| ≤ (m:ℝ)/8) (hx : |x| ≤ (m:ℝ)/8)
    (hv : |v| ≤ (m:ℝ)/2) (hc' : H K m (σ+1)*|c-x| ≤ τ)
    (he : |a-row K (R d) c v| ≤ τ) :
    |a-row K (R d) x v| ≤ 2*τ ∧
    |a-row K (R (trial σ (profile r))) x v| ≤ 4*τ := by
  have hh := (row_state hk (Nat.cast_nonneg _) (by positivity : 0 ≤ σ+1) hc hx hv d).trans hc'
  have ht : |a-row K (R d) x v| ≤ 2*τ :=
    (abs_sub_le _ _ _).trans ((add_le_add he hh).trans (by linarith))
  exact ⟨ht,(abs_sub_le _ _ _).trans ((add_le_add ht (ho.cost K x v hv)).trans (by linarith))⟩
end Wits.Gaussian.Cutoff

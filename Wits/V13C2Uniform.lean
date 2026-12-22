/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13C2Force

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

open Branch
variable {D : Branch p a b}
namespace Probe
variable {H : Probe D} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

theorem max_shift {M : Mesh a b n} (hp : H.projects M P) (hc : 0 < c)
    (hd : ∀ i < n, ∀ s, |H.defect M i s| < c*D.margin M i s) :
    ∀ i ≤ n, |H.shift n P (M.edge i)| < c := by
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image (Finset.range (n+1))
    (fun i => |H.shift n P (M.edge i)|) ⟨n,by simp⟩
  have hmax : ∀ i ≤ n, |H.shift n P (M.edge i)| ≤ |H.shift n P (M.edge j)| :=
    fun i hi => hm i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  intro i hi
  apply (hmax i hi).trans_lt
  by_contra! hh
  let A := fun k => ∫ y in M.edge k..M.edge (k+1), H.force M P (M.edge j) y
  have h1 : ∀ k < n, incident M k (M.edge j) → 0 < A k :=
    fun k hk h => H.force_side hp.2.1 hk h hmax hc hh (hd k hk)
  have hz := H.force_zero hp (M.edge j)
  rw [M.total_int (H.force_cont hp.2.1 _)] at hz
  apply (ne_of_gt (show 0 < ∑ k ∈ Finset.range n, A k from ?_)) hz
  apply Finset.sum_pos'
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases h : incident M k (M.edge j)
    · exact (h1 _ hk' h).le
    exact (H.zero_away hk' h).ge
  obtain ⟨m,hm,_,hy⟩ := M.left_covered (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  refine ⟨m,Finset.mem_range.mpr hm,h1 _ hm ?_⟩
  rcases hy with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem nodal_bound (hl : Tendsto L atTop atTop) (hg : ∀ n, D.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ i ≤ L n, |H.shift (L n) (U n) ((M n).edge i)| < c :=
  (defect_small (H := H) hl hg hc).mono (fun n hn => max_shift (hp n) hc hn)

theorem shift_limit (hl : Tendsto L atTop atTop) (hg : ∀ n, D.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) (hi : ∀ n, r n ≤ L n) :
    Tendsto (fun n => H.shift (L n) (U n) ((M n).edge (r n))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [nodal_bound hl hg hp hε] with n hn
  rw [Real.dist_eq,sub_zero]
  exact hn _ (hi n)

namespace Zoom
theorem residual (Z : D.Zoom M r x) (hp : ∀ n, H.projects (M n) (U n))
    (hz : ∀ n, X n ∈ zone) (ht : Tendsto X atTop (𝓝 z)) :
    Tendsto (fun n => (L n:ℝ)^2*
      (H.T ((M n).atZ (r n) (X n))-U n ((M n).atZ (r n) (X n)))) atTop
        (𝓝 (res 1 (H.bend x) z)) := by
  have h1 := shift_limit (r := r) Z.many Z.equal hp (fun n => (Z.index n).le)
  have h2 := shift_limit (r := fun n => r n+1) Z.many Z.equal hp Z.index
  have htt := ht.add_const (1/2:ℝ)
  have hh := (shape (H := H) Z hz ht).add (((htt.const_sub 1).mul h1).add (htt.mul h2))
  rw [mul_zero,mul_zero,add_zero,add_zero] at hh
  exact hh.congr' (.of_forall fun n => (H.split_scaled (hp n).2.1 (Z.index n) (hz n)).symm)
end Zoom
theorem uniform_error (hl : Tendsto L atTop atTop) (hg : ∀ n, D.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc a b, |U n x - H.T x| ≤ C/(L n:ℝ)^2 := by
  obtain ⟨D,hD,hd⟩ := D.width_le
  obtain ⟨B,hB,hb⟩ := cont_bound H.bc
  obtain ⟨Q,hQ,hq⟩ := cont_bound H.smooth.cont
  refine ⟨1+B+Q*D^2,by positivity,?_⟩
  filter_upwards [nodal_bound hl hg hp one_pos] with n hn
  have hN := (M n).hn
  have hh (i) (hi : i ≤ L n) :
      |U n ((M n).edge i)-H.T ((M n).edge i)| ≤ (1+B)/(L n:ℝ)^2 := by
    have h := (abs_sub_le ((L n:ℝ)^2*(H.T ((M n).edge i)-U n ((M n).edge i)))
      (H.bias ((M n).edge i)) 0).trans
        (add_le_add (hn i hi).le (by rw [sub_zero];exact hb _ ((M n).node hi) : |H.bias ((M n).edge i)-0| ≤ B))
    rw [sub_zero,abs_mul,abs_of_nonneg (sq_nonneg _)] at h
    rw [abs_sub_comm,le_div_iff₀' (by positivity)]
    exact h
  intro x hx
  apply (abs_sub_le (U n x) ((M n).line H.T x) (H.T x)).trans
  apply (add_le_add (interp_nodes (hp n).2.1 hh hx)
    (interp_grid hQ.le H.smooth.first H.smooth.second hq (hd (hg n)) hx)).trans
  exact le_of_eq (by rw [div_pow];ring)

end Probe
end Wits.Gaussian.Spline.Off

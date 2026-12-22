/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffLeast

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable (H : Branch p a b) {M : Mesh a b n}

def cum (x : ℝ) := ∫ t in a..x, H.ρ t
theorem interval (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    IntervalIntegrable H.ρ volume x y :=
  (H.dens_cont.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
theorem cumulative : ContinuousOn H.cum (Icc a b) := by
  have hu := intervalIntegral.continuousOn_primitive_interval'
    (H.interval (left_mem_Icc.mpr H.ab.le) (right_mem_Icc.mpr H.ab.le)) left_mem_uIcc
  rw [uIcc_of_le H.ab.le] at hu
  exact hu
theorem cum_sub (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    H.cum y - H.cum x = ∫ t in x..y, H.ρ t :=
  sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (H.interval (left_mem_Icc.mpr H.ab.le) hx) (H.interval hx hy)).symm
theorem cum_strict : StrictMonoOn H.cum (Icc a b) := by
  intro x hx y hy h
  obtain ⟨r,hr,hl⟩ := H.dens_min
  rw [← sub_pos,H.cum_sub hx hy]
  apply lt_of_lt_of_le _ (intervalIntegral.integral_mono_on h.le
    (intervalIntegrable_const (c := r)) (H.interval hx hy)
    (fun z hz => hl z (Icc_subset_Icc hx.1 hy.2 hz)))
  rw [intervalIntegral.integral_const,smul_eq_mul]
  exact mul_pos (sub_pos.mpr h) hr
theorem mesh_exists (hn : 0 < n) : ∃ M : Mesh a b n, H.graded M := by
  have h0 : H.cum a = 0 := by simp [cum]
  have h1 : H.cum b = 1 := by
    rw [cum,intervalIntegral.integral_of_le H.ab.le,← integral_Icc_eq_integral_Ioc]
    exact H.prob
  have hn' : 0 < (n:ℝ) := by positivity
  have he (j : ℕ) : ∃ z ∈ Icc a b, H.cum z = ((min j n:ℕ):ℝ)/(n:ℝ) := by
    apply intermediate_value_Icc H.ab.le H.cumulative
    rw [h0,h1]
    exact ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast min_le_right j n)⟩
  choose u hu hf using he
  have h (j) (hj : j ≤ n) : H.cum (u j) = j/(n:ℝ) := by rw [hf,min_eq_left hj]
  have hleft : u 0 = a := H.cum_strict.injOn (hu 0) (left_mem_Icc.mpr H.ab.le)
    (by rw [h 0 (Nat.zero_le _),h0];simp)
  have hright : u n = b := H.cum_strict.injOn (hu n) (right_mem_Icc.mpr H.ab.le)
    (by rw [h _ le_rfl,h1,div_self hn'.ne'])
  have hinc (i) (hi : i < n) : u i < u (i+1) := by
    apply (H.cum_strict.lt_iff_lt (hu i) (hu (i+1))).mp
    rw [h _ hi.le,h _ hi]
    exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hn'
  refine ⟨⟨u,hn,hleft,hright,hinc⟩,?_⟩
  intro i hi
  change (∫ x in u i..u (i+1), H.ρ x) = _
  rw [← H.cum_sub (hu i) (hu (i+1)),h _ hi,h _ hi.le,Nat.cast_succ]
  ring

theorem cum_knot (hg : H.graded M) (hi : i ≤ n) : H.cum (M.edge i) = i/(n:ℝ) := by
  induction i with
  | zero => simp [cum,M.left]
  | succ i ih =>
    have h := H.cum_sub (M.node (Nat.le_of_succ_le hi)) (M.node hi)
    rw [hg i hi,ih (Nat.le_of_succ_le hi)] at h
    rw [Nat.cast_succ,add_div]
    linarith
theorem knot_unique {G : Mesh a b n} (hg : H.graded M) (hg' : H.graded G) (hi : i ≤ n) :
    M.edge i = G.edge i :=
  H.cum_strict.injOn (M.node hi) (G.node hi) ((H.cum_knot hg hi).trans (H.cum_knot hg' hi).symm)
end Branch

end Wits.Gaussian.Spline.Off

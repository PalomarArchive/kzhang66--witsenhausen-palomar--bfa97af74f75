/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PointLimits

@[expose] public section
/- Corollary 4.6. Brackets use only values of the retained rational
   signals and rational receiver approximations with a dyadic margin. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters.ProbeData.Probes
open Search Grid Intervals
set_option maxHeartbeats 1000000
variable {p : Parameters} {w : p.ProbeData} {x y : ℝ} (b : w.Probes x y)

theorem l_bound (i) : x-2*pad i < (b.l i:ℝ) ∧ (b.l i:ℝ) < x+2*pad i :=
  ⟨(b.left i).1,by linarith [(b.left i).2.1,pad_pos i]⟩
theorem u_bound (i) : x-2*pad i < (b.u i:ℝ) ∧ (b.u i:ℝ) < x+2*pad i :=
  ⟨by linarith [(b.right i).1,pad_pos i],(b.right i).2.1⟩

theorem row_bound (i : ℕ) (r : Bits) {z : ℕ → ℚ}
    (hz : ∀ j, x-2*pad j < (z j:ℝ) ∧ (z j:ℝ) < x+2*pad j)
    (hm : p.missed (w.N (b.q i)) (z i)) (v : ℝ) :
    Wits.row (p.k^2) (R (p.d r)) (z i) (b.S z i (trunc (w.e.width (b.q i)) r)) ≤
    Wits.row (p.k^2) (R (p.d r)) (z i) v + 9*tau (b.q i) := by
  have hg := w.row _ r (z i) (((probe_bounds hz).1 i).trans (b.X i)) hm
  have he := (le_abs_self _).trans hg
  change Wits.row (p.k^2) (R (p.d r)) (z i) (b.S z i (trunc (w.e.width (b.q i)) r)) -
    Wits.row (p.k^2) (R (p.d r)) (z i) (p.T r (z i)) ≤ 9*tau (b.q i) at he
  exact (sub_le_iff_le_add'.mp he).trans (add_le_add ((p.signal_last r _).1 v) le_rfl)

theorem signal_inside (i) (v) (hv : v ∈ p.optVals x) :
    ∃ s ∈ b.survivors i, b.S b.l i s - pad i ≤ v ∧ v ≤ b.S b.u i s + pad i := by
  obtain ⟨r,hr,ho⟩ := hv
  refine ⟨_,w.included hr (b.q i),?_,?_⟩
  · have h := Uniform.point_lower ho (b.row_bound i r b.l_bound (b.left i).2.2 v)
    have h1 := absorb (show (pad i:ℝ) ≤ x-b.l i by linarith [(b.left i).2.1]) (b.margin i) h
    exact sub_le_comm.mp h1
  have h := Uniform.point_upper ho (b.row_bound i r b.u_bound (b.right i).2.2 v)
  have h1 := absorb (show (pad i:ℝ) ≤ (b.u i:ℝ)-x by linarith [(b.right i).1]) (b.margin i) h
  exact sub_le_iff_le_add'.mp h1

theorem receiver_inside (i) (v) (hv : v ∈ p.recVals y) :
    ∃ s ∈ b.survivors i, b.H i s - pad i ≤ v ∧ v ≤ b.H i s + pad i := by
  obtain ⟨r,hr,rfl⟩ := hv
  refine ⟨_,w.included hr (b.q i),?_⟩
  have hh : |b.H i (trunc (w.e.width (b.q i)) r) - p.d r y| ≤ pad i :=
    (w.localH _ r _ (b.Y i)).trans (b.small i)
  refine ⟨sub_le_comm.mp (abs_le.mp hh).2,?_⟩
  rw [abs_sub_comm] at hh
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hh)

theorem interval_pair :
    ∃ a c d e,
      Bracket (p.optVals x) b.survivors (b.S b.l) (b.S b.u) pad a c ∧
      Bracket (p.recVals y) b.survivors b.H b.H pad d e := by
  have hf (i) : (b.survivors i).Finite := retained_finite _ _
  have hn (i) : (b.survivors i).Nonempty := w.retained_ne _
  obtain ⟨a,c,h⟩ := bracket (p.point_nonempty x y).1 hf hn
    (fun i r => (w.finite (b.q i) r).rat (b.l i))
    (fun i r => (w.finite (b.q i) r).rat (b.u i))
    (b.S_cluster b.l_bound (fun i => (b.left i).2.2))
    (b.S_cluster b.u_bound (fun i => (b.right i).2.2)) pad_zero b.signal_inside
  have hr (i r) : ∃ z : ℚ, b.H i r = z := w.rationalH _ _ y
  obtain ⟨d,e,h'⟩ := bracket (p.point_nonempty x y).2 hf hn hr hr
    b.H_cluster b.H_cluster pad_zero b.receiver_inside
  exact ⟨a,c,d,e,h,h'⟩
end Wits.Gaussian.Parameters.ProbeData.Probes

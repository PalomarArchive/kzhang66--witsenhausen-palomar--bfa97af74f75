/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CoverStop

@[expose] public section
/- Point probes on the same retained lists as the quantitative cover.
   The receiver endpoint probe rounds the continuous truncated receiver.
   This avoids evaluating a discontinuous step function at an oracle input. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Grid Cutoff Intervals
set_option maxHeartbeats 1200000
namespace Plan
variable {p : Parameters} (w : p.Plan)

theorem round_exists (q : ℕ) : ∃ n, mesh n ≤ tau q/2 :=
  (mesh_zero.eventually (ge_mem_nhds (half_pos (tau_pos _)))).exists

def pointH (q : ℕ) (r : Bits) (y : ℝ) : ℝ :=
  down (round_exists q).choose (approx p.σ (gridN (w.m q)) r y)

theorem point_approx (q : ℕ) (r : Bits) {y : ℝ} (hy : |y| ≤ (w.m q:ℝ)/8) :
    |w.pointH q (trunc (w.width q) r) y - p.d r y| ≤ tau q := by
  have hc := w.cutoff_checks q
  have hm := (p.from_checks hc).1
  have hs := p.hs
  have h0 := Nat.cast_nonneg (α := ℝ) (w.m q)
  have hu := (uniform_receiver hm (show 100*w.m q^2 ≤ gridN (w.m q) from le_rfl)
    hs r (show |y| ≤ (w.m q:ℝ) by linarith)).trans hc.obs
  rw [pointH,← fixed_prefix (w.extension q r)]
  apply (abs_sub_le _ (approx p.σ (gridN (w.m q)) r y) _).trans
  apply (add_le_add ((down_error _ _).trans (round_exists q).choose_spec) hu).trans
  unfold precision
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h0 (tau_pos q).le,mul_nonneg hs.le (tau_pos q).le,tau_pos q]

namespace Output
variable {w} (a : w.Output)
def probesData : p.ProbeData where
  e := a.e
  S := a.S
  h := w.pointH
  N := fun q => gridN (w.m q)
  B := p.growthCap
  rad := fun q => (w.m q:ℝ)/8
  high := w.inside
  obj := a.obj
  finite := fun q r => (a.finite q r).1
  rationalH := fun _ _ _ => ⟨_,rfl⟩
  signal := by
    intro q r x hr
    have h := a.approximation.sig q r x
    rwa [via,hr] at h
  row := by
    intro q r x hx hu
    have hg : 0 ≤ p.gap r x (via a.e a.S q r x) := sub_nonneg.mpr ((p.signal_last r x).1 _)
    rw [abs_of_nonneg hg]
    exact (a.eval q r).choose_spec.2.gap x hx hu
  localH := by
    intro q r y hy
    rw [via,a.dims]
    exact w.point_approx q r hy

theorem probe_survivors {x y : ℝ} (b : a.probesData.Probes x y) (i : ℕ) :
    b.survivors i = Machine.bits '' (↑(Machine.survivors (b.q i) (a.scores (b.q i))) :
      Set (Machine.Word (a.e.width (b.q i)))) := (a.all_survivors _).symm

theorem corollary_4_6_grid (x y : ℝ) :
    ∃ (b : a.probesData.Probes x y) (l u f g : ℕ → ℚ),
      (∀ i, b.survivors i = Machine.bits '' (↑(Machine.survivors (b.q i) (a.scores (b.q i))) :
        Set (Machine.Word (a.e.width (b.q i))))) ∧
      Bracket (p.optVals x) b.survivors (b.S b.l) (b.S b.u) pad l u ∧
      Bracket (p.recVals y) b.survivors b.H b.H pad f g ∧
      Nested (p.optVals x) (lower l) (upper u) ∧
      Tendsto (fun i => (lower l i:ℝ)) atTop
        (𝓝 (sInf ((fun T => sSup (T '' Iio x)) '' p.canonical))) ∧
      Tendsto (fun i => (upper u i:ℝ)) atTop (𝓝 (sSup ((fun T => T x) '' p.canonical))) ∧
      Nested ((fun T => p.fit T y) '' p.canonical) (lower f) (upper g) ∧
      (∀ v : ℝ, (∀ T ∈ p.canonical, ContinuousAt T x ∧ T x = v) →
        Stops (lower l) (upper u) v) ∧
      (∀ v : ℝ, (∀ T ∈ p.canonical, p.fit T y = v) → Stops (lower f) (upper g) v) := by
  obtain ⟨b,l,u,f,g,_,hs,hh,h⟩ := a.probesData.intervals x y
  exact ⟨b,l,u,f,g,a.probe_survivors b,hs,hh,hs.limits,h⟩
end Output
end Plan
end Wits.Gaussian.Parameters

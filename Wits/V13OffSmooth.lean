/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffPrice

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

structure Smooth (a b : ℝ) (f g h : ℝ → ℝ) : Prop where
  first : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x
  second : ∀ x ∈ Icc a b, HasDerivWithinAt g (h x) (Icc a b) x
  cont : ContinuousOn h (Icc a b)

theorem Smooth.estimate (s : Smooth a b f g h) {N : Mesh a b n}
    (hi : i < n) (hz : z ∈ zone) (c : ℝ)
    (hn : 0 ≤ B) (hb : ∀ v ∈ N.cell i, |h v-c| ≤ B) :
    |f (N.atZ i z)-N.line f (N.atZ i z)-N.width i^2*(c/2*(z^2-1/4))| ≤ B*N.width i^2 := by
  let F := fun v => f v-v^2*c/2
  let G := fun v => g v-v*c
  have hf (x) (hx : x ∈ N.cell i) : HasDerivWithinAt F (G x) (N.cell i) x := by
    have hh := (((hasDerivAt_id' x).pow 2).mul_const c).div_const 2
    convert ((s.first x (N.subset hi hx)).mono (N.subset hi)).sub hh.hasDerivWithinAt using 1
    unfold G;ring
  have hg (x) (hx : x ∈ N.cell i) : HasDerivWithinAt G (h x-c) (N.cell i) x := by
    simpa only [one_mul] using ((s.second x (N.subset hi hx)).mono (N.subset hi)).fun_sub
      ((hasDerivAt_id' x).mul_const c).hasDerivWithinAt
  have ht : z+1/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hw := interpolation (N.inc i hi).le ht.1 ht.2 hf hg hb hn
  rw [N.z_eq,N.line_cell f hi ht,abs_sub_comm]
  convert hw using 2
  · unfold F Mesh.width blend
    ring
  rfl

theorem Zoom.max_gap (Z : H.Zoom M r x) (hc : ContinuousOn h (Icc a b)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n, 0 ≤ e n ∧
      ∀ v ∈ (M n).cell (r n), |h v-h x| ≤ e n := by
  have ha (n : ℕ) := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ((M n).inc _ (Z.index n)).le)
    ((hc.mono ((M n).subset (Z.index n))).sub continuousOn_const).abs (f := fun v => |h v-h x|)
  choose y hy hm using ha
  have hl := ((Z.along hc hy).sub_const (h x)).abs
  rw [sub_self,abs_zero] at hl
  exact ⟨_,hl,fun n => ⟨abs_nonneg _,fun _ hv => hm n hv⟩⟩

def tilt (H : Branch p a b) (h : ℝ → ℝ) (x : ℝ) := h x/(12*H.ρ x^2)
def profile (H : Branch p a b) (N : Mesh a b n) (f h : ℝ → ℝ) (x : ℝ) :=
  (n:ℝ)^2*(f x-N.line f x)+N.line (H.tilt h) x

theorem tilt_cont (H : Branch p a b) (hc : ContinuousOn h (Icc a b)) :
    ContinuousOn (H.tilt h) (Icc a b) :=
  hc.div (continuousOn_const.mul (H.dens_cont.pow 2)) (fun x hx => by have := H.dens_pos x hx;positivity)

theorem prof_cont (H : Branch p a b) (N : Mesh a b n) (s : Smooth a b f g h) :
    ContinuousOn (H.profile N f h) (Icc a b) := by
  have h₀ : ContinuousOn f (Icc a b) := fun x hx => (s.first x hx).continuousWithinAt
  exact (continuousOn_const.mul (h₀.sub (N.line_cont _).continuousOn)).add (N.line_cont _).continuousOn
end Branch
end Wits.Gaussian.Spline.Off

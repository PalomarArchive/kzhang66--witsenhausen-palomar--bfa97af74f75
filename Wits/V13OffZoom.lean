/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CurveMean
public import Wits.V13OffProjection

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

structure Zoom (H : Branch p a b) {L : ℕ → ℕ} (M : ∀ n, Mesh a b (L n)) (r : ℕ → ℕ)
    (x : ℝ) : Prop where
  many : Tendsto L atTop atTop
  equal : ∀ n, H.graded (M n)
  index : ∀ n, r n < L n
  base : x ∈ Icc a b
  approach : Tendsto (fun n => (M n).edge (r n)) atTop (𝓝 x)

namespace Zoom
variable (Z : H.Zoom M r x)
include Z
theorem sub {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    H.Zoom (L := L ∘ k) (fun n => M (k n)) (r ∘ k) x :=
  ⟨Z.many.comp hk,fun _ => Z.equal _,fun _ => Z.index _,Z.base,Z.approach.comp hk⟩
theorem width : Tendsto (fun n => (M n).width (r n)) atTop (𝓝 0) := by
  obtain ⟨D,_,hd⟩ := H.width_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp Z.many))
    (fun n => ((M n).positive (Z.index n)).le)
    (fun n => hd (Z.equal n) _ (Z.index n))
theorem approach_right : Tendsto (fun n => (M n).edge (r n+1)) atTop (𝓝 x) := by
  have h := Z.approach.add Z.width
  rw [add_zero] at h
  simpa [Mesh.width] using h
theorem tendsto_cell (hx : ∀ n, X n ∈ (M n).cell (r n)) :
    Tendsto X atTop (𝓝[Icc a b] x) := by
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le Z.approach
    Z.approach_right (fun n => (hx n).1) (fun n => (hx n).2),
    .of_forall (fun n => (M n).subset (Z.index n) (hx n))⟩
theorem along (hf : ContinuousOn f (Icc a b)) (hx : ∀ n, X n ∈ (M n).cell (r n)) :
    Tendsto (fun n => f (X n)) atTop (𝓝 (f x)) :=
  (hf x Z.base).tendsto.comp (Z.tendsto_cell hx)
theorem at_z (hf : ContinuousOn f (Icc a b)) (hX : ∀ n, X n ∈ zone) :
    Tendsto (fun n => f ((M n).atZ (r n) (X n))) atTop (𝓝 (f x)) :=
  Z.along hf (fun n => (M n).z_mem (Z.index n) (hX n))
theorem left (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => f ((M n).edge (r n))) atTop (𝓝 (f x)) :=
  Z.along hf (fun n => left_mem_Icc.mpr ((M n).inc _ (Z.index n)).le)
theorem right (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => f ((M n).edge (r n+1))) atTop (𝓝 (f x)) :=
  Z.along hf (fun n => right_mem_Icc.mpr ((M n).inc _ (Z.index n)).le)
end Zoom
end Branch

end Wits.Gaussian.Spline.Off

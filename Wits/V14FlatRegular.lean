/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Curved
public import Wits.AffineRigidity

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search V13.Design
variable {p : Parameters} {T S H : ℝ → ℝ} {K : Set ℝ}
variable {a b t w ε δ : ℝ} {C : Finset ℝ}
variable {α x : ℝ} {I : Set ℝ}
open V13.Design.Mesh
variable {U Hs : ℕ → ℝ → ℝ} {D : ℕ → Finset ℝ} {F : ℝ → ℝ}
variable {M : ℕ → ℕ} {B z : ℝ}

theorem flat_interval {f : ℝ → ℝ}
    (h : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) {x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : f x = f y := by
  have hm {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (hl : u < v) : f u = f v := by
    have hs : Icc u v ⊆ Ioo a b := fun z hz => ⟨hu.1.trans_le hz.1,hz.2.trans_lt hv.2⟩
    obtain ⟨z,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hl
      (fun _ hx => (h _ (hs hx)).continuousAt.continuousWithinAt)
      (fun _ hx => h _ (hs (Ioo_subset_Icc_self hx)))
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right
      (sub_pos.mpr hl).ne')).symm
  rcases lt_trichotomy x y with hl|hl|hl
  · exact hm hx hy hl
  · rw [hl]
  · exact (hm hy hx hl).symm

theorem no_bend (ht : T ∈ p.canonical) (hi : Integrable (Mesh.weight p T))
    (hz : Mesh.massW p T = 0) : ∀ x ∈ clear T, deriv (deriv T) x = 0 := by
  have he : Mesh.weight p T =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae ((clear_ae ht).mono
      (fun _ hx => (weight_regular p hx).1)) hi).mp hz
  have h0 : volume (curved T) = 0 := by
    apply measure_mono_null _ (ae_iff.mp he)
    intro x hx hzero
    have h1 := (weight_regular p hx.1).2
    have h2 : Mesh.weight p T x = 0 := hzero
    rw [h2,zero_pow (by decide : 5 ≠ 0)] at h1
    exact (mul_pos (factor_pos p hx.1) (pow_pos hx.2 2)).ne h1
  intro x hx
  by_contra hf
  exact (curved_open T).measure_pos volume ⟨x,hx,abs_pos.mpr hf⟩ |>.ne h0.symm

theorem zero_to_line (ht : T ∈ p.canonical) (hi : Integrable (Mesh.weight p T))
    (hz : Mesh.massW p T = 0) :
    ∃ u v : ℝ, ∀ x, T x = u+v*x := by
  obtain ⟨r,_,rfl⟩ := p.canonical_stream ht
  obtain ⟨a,b,hab,hsub⟩ := (clear_open _).exists_Ioo_subset (clear_ae ht).exists
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hab
  let v := deriv (p.T r) x
  have hd (y) (hy : y ∈ Ioo a b) : HasDerivAt (deriv (p.T r)) 0 y := by
    rw [← no_bend ht hi hz y (hsub hy)]
    exact (hsub hy).1.deriv.differentiableAt.hasDerivAt
  have hl (y) (hy : y ∈ Ioo a b) : HasDerivAt (fun z => p.T r z - v*z) 0 y := by
    have h1 : deriv (p.T r) y = v := flat_interval hd hy hx
    simpa [h1] using (hsub hy).1.differentiableAt.hasDerivAt.fun_sub ((hasDerivAt_id' y).const_mul v)
  refine ⟨p.T r x - v*x,v,p.affine_identity hab (.of_forall fun y hy => ?_)⟩
  exact (sub_eq_iff_eq_add.mp (flat_interval hl hy hx))

theorem line_to_zero (p : Parameters) {u v : ℝ} (he : ∀ x, T x = u+v*x) :
    Mesh.massW p T = 0 := by
  have hd : deriv T = fun _ => v := by
    rw [funext he]
    funext x
    simpa using (((hasDerivAt_id' x).const_mul v).const_add u).deriv
  unfold Mesh.massW Mesh.weight
  simp [hd,Real.zero_rpow (by norm_num : (1:ℝ)/5 ≠ 0)]

end Wits.Gaussian.V14

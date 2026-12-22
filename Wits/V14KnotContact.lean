/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14TwoRegions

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
open scoped Classical
variable {J : Set ℝ} {c d q : ℝ}

theorem contact_fifth (hd : 0 < d)
    (h : ∀ c : ℝ, 0 < c → tangent c w q + tangent d (d-w) (1-q) ≤ d^5) :
    q = w/d := by
  let g := fun c : ℝ => 4*c^5*q - 5*c^4*w
  have hl : IsLocalMin g d := by
    filter_upwards [lt_mem_nhds hd] with c hc
    change g d ≤ g c
    have hu := h c hc
    unfold tangent at hu
    unfold g
    linarith only [hu]
  have hy : HasDerivAt g (20*d^4*q - 20*d^3*w) d := by
    unfold g
    convert ((((hasDerivAt_id' d).pow 5).const_mul 4).mul_const q).sub
      ((((hasDerivAt_id' d).pow 4).const_mul 5).mul_const w) using 1
    ring
  rw [eq_div_iff hd.ne']
  apply mul_left_cancel₀ (pow_pos hd 3).ne'
  linarith only [hl.hasDerivAt_eq_zero hy]

theorem PieceSequence.tile_limit (s : PieceSequence p T U Hs D)
    (hm : Tendsto M atTop atTop) (hd : ∀ᶠ n in atTop, (D n).card ≤ M n)
    (hI : MeasurableSet I) (j : ℕ) (ha : α ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hd' : 0 < d)
    (he : Tendsto (scale p M U Hs) atTop (𝓝 (d^5/720)))
    (hq : Tendsto (fun n => cutShare (M n) (D n) I) atTop (𝓝 q)) :
    tangent c (α * tileMass p T I j) q + tangent d (α * tileMass p T Iᶜ j) (1-q) ≤ d^5 := by
  obtain ⟨N,R,hn⟩ := s.two_tiles hm hd hI j ha hc hd'
  have hh (m : ℕ) : Tendsto (fun n => (m:ℝ)/(M n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  have h1 := (hq.add (hh N)).const_mul (4*c^5)
  have h2 := ((hq.const_sub 1).add (hh R)).const_mul (4*d^5)
  have h3 := (h1.const_sub (5*c^4*(α * tileMass p T I j))).add
    (h2.const_sub (5*d^4*(α * tileMass p T Iᶜ j)))
  rw [add_zero,add_zero] at h3
  have h4 := he.const_mul 720
  rw [show 720*(d^5/720) = d^5 by ring] at h4
  exact le_of_tendsto_of_tendsto h3 h4 hn

theorem PieceSequence.unscaled_tile (s : PieceSequence p T U Hs D)
    (hm : Tendsto M atTop atTop) (hd : ∀ᶠ n in atTop, (D n).card ≤ M n)
    (hI : MeasurableSet I) (j : ℕ) (hc : 0 < c) (hd' : 0 < d)
    (he : Tendsto (scale p M U Hs) atTop (𝓝 (d^5/720)))
    (hq : Tendsto (fun n => cutShare (M n) (D n) I) atTop (𝓝 q)) :
    tangent c (tileMass p T I j) q + tangent d (tileMass p T Iᶜ j) (1-q) ≤ d^5 := by
  have ha : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have h1 := ((ha.mul_const (tileMass p T I j)).const_mul (5*c^4)).sub_const (4*c^5*q)
  have h2 := ((ha.mul_const (tileMass p T Iᶜ j)).const_mul (5*d^4)).sub_const (4*d^5*(1-q))
  have h3 := h1.add h2
  rw [one_mul,one_mul] at h3
  apply le_of_tendsto h3
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with α hα
  exact s.tile_limit hm hd hI j hα hc hd' he hq

end Wits.Gaussian.V14

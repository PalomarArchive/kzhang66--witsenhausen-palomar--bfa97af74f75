/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Quadratic
public import Wits.AffineRigidity

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

theorem primitive_affine (hk : 0 < K) (hd : Continuous h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (P : BiPoly) (hp : P ≠ 0)
    (hs : ∀ z, substitute P (deriv (primitive K h)) z = 0) :
    ∃ u v, ∀ t, inverseState K (R h) t = u+v*t := by
  obtain ⟨hf,_,_,he⟩ := extend_inverse K hd hb hg
  obtain ⟨c,hc,hq⟩ := primitive_bound hk hd hb hg
  obtain ⟨u,v,w,h1⟩ := real_quadratic hf (algebraic_growth P hp hs) hc hq
  refine ⟨v,2*w,fun t => ?_⟩
  have ht := (hf (t:ℂ)).hasDerivAt.real_of_complex
  rw [he,Complex.ofReal_re] at ht
  simp_rw [h1] at ht
  have h2 := (((hasDerivAt_id' t).const_mul v).const_add u).add
    (((hasDerivAt_id' t).pow 2).const_mul w)
  exact (ht.unique h2).trans (by ring)

theorem affine_from_graph (ht : T ∈ p.canonical) (P : BiPoly) (hp : P ≠ 0)
    (hm : 0 < p.source {x | evaluate P x (T x) = 0}) :
    ∃ a b, ∀ x, T x = a+b*x := by
  obtain ⟨q,t,st⟩ := canonical_data ht
  obtain ⟨r,hr,rfl⟩ := p.canonical_stream ht
  rw [(p.in_canonical hr).2] at q t
  have hh : Continuous (p.d r) := trial_cont _ _
  have hb : 0 ≤ 2*(p.σ+1) := by have := p.hs; positivity
  have hg (y) : |p.d r y| ≤ 2*|y|+2*(p.σ+1) := trial_bound p.hs (profile r) y
  obtain ⟨_,hf,_,he⟩ := extend_inverse (p.k^2) hh hb hg
  have hi (x) := inverse_state p.Kpos q (t x).1
  have hs := relation_identity P hf (T := p.T r)
    (fun x => by rw [he,hi]) st hm
  obtain ⟨u,v,h⟩ := primitive_affine p.Kpos hh hb hg P hp hs
  have hh' (x) := (h _).symm.trans (hi x)
  have hv : v ≠ 0 := by
    intro h0
    have h1 := hh' 0
    have h2 := hh' 1
    rw [h0,zero_mul,add_zero] at h1 h2
    linarith
  refine ⟨-u/v,1/v,fun x => ?_⟩
  field_simp
  linarith only [hh' x]

theorem theorem_S19_1_algebraic (ht : T ∈ p.canonical) (P : BiPoly) (hp : P ≠ 0)
    (hm : 0 < p.source {x | evaluate P x (T x) = 0}) :
    ∃ b > 0, ∀ x, T x = b*x := by
  obtain ⟨a,b,he⟩ := affine_from_graph ht P hp hm
  obtain ⟨h0,h1,_⟩ := p.affine_rigidity ht.1 ht.2.1 zero_lt_one
    (a := a) (b := b) (.of_forall fun x _ => he x)
  exact ⟨b,h1,fun x => by rw [he,h0,zero_add]⟩

end Wits.Gaussian.V11

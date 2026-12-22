/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14AffineLiminf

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
variable {m : ℕ} {P : (ℝ → ℝ) → Prop}

def freeDesign (_ : ℝ → ℝ) := True

theorem any_design (S : ℝ → ℝ) (_ : Monotone S) : freeDesign S := trivial

theorem W_nonneg (ht : T ∈ p.canonical) : 0 ≤ Mesh.massW p T :=
  integral_nonneg_of_ae ((clear_ae ht).mono fun _ hx => (weight_regular p hx).1)

theorem W_le (_ht : T ∈ p.canonical) (hs : S ∈ p.canonical)
    (h : coeff p T ≤ coeff p S) : Mesh.massW p T ≤ Mesh.massW p S := by
  by_contra! hn
  exact not_lt.mpr h (div_lt_div_of_pos_right (pow_lt_pow_left₀ hn (W_nonneg hs)
    (by decide : 5 ≠ 0)) (by norm_num : (0:ℝ)<720))

theorem W_is_least (ht : minimalW p T) :
    IsLeast (Mesh.massW p '' p.canonical) (Mesh.massW p T) := by
  refine ⟨mem_image_of_mem _ ht.1,?_⟩
  rintro _ ⟨S,hs,rfl⟩
  exact W_le ht.1 hs (ht.2 S hs)

theorem affine_positive (ht : minimalW p T) (hi : Integrable (Mesh.weight p T)) :
    0 < coeff p T ↔ ¬ ∃ S ∈ p.canonical, ∃ u v : ℝ, ∀ x, S x = u+v*x := by
  constructor
  · rintro h ⟨S,hs,u,v,hh⟩
    have he := h.trans_le (ht.2 S hs)
    simp [coeff,line_to_zero p hh] at he
  · intro h
    have hpos : 0 < Mesh.massW p T := lt_of_le_of_ne (W_nonneg ht.1) fun h0 =>
      h ⟨T,ht.1,zero_to_line ht.1 hi h0.symm⟩
    unfold coeff
    positivity

theorem value_to_sequence (hu : upperDesign p) (ht : minimalW p T)
    (hm : Tendsto M atTop atTop)
    (he : Tendsto (fun n => (M n:ℝ)^4 * (p.cost (U n) (Hs n) -
      affValue p freeDesign (M n))) atTop (𝓝 0)) :
    Tendsto (scale p M U Hs) atTop (𝓝 (coeff p T)) := by
  have hl := ((value_limit hu any_design ht).comp hm).add he
  rw [add_zero] at hl
  exact hl.congr' (.of_forall fun n => by
    simp only [Function.comp_apply,scaledValue,scale]
    ring)

theorem select_knots (hu : upperDesign p) (ht : minimalW p T)
    (ha : ∀ n, Admissible p.source (U n) (Hs n))
    (hm : Tendsto M atTop atTop)
    (hd : ∀ᶠ n in atTop, affineAway (U n) (D n) ∧ (D n).card < M n)
    (hv : MemLp S 2 p.source)
    (hs : Tendsto (fun n => ∫ x, (U n x - S x)^2 ∂p.source) atTop (𝓝 0))
    (he : Tendsto (fun n => (M n:ℝ)^4 * (p.cost (U n) (Hs n) -
      affValue p freeDesign (M n))) atTop (𝓝 0)) :
    ∃ V, minimalW p V ∧ S =ᵐ[p.source] V ∧ Mesh.massW p V = Mesh.massW p T ∧
      (0 < Mesh.massW p V → ∀ I : Set ℝ, OrdConnected I →
        Tendsto (fun n => cutShare (M n) (D n) I) atTop
          (𝓝 ((∫ x in I, Mesh.weight p V x) / Mesh.massW p V))) := by
  have hl := value_to_sequence hu ht hm he
  have hb := (hl.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  have hd' := hd.mono fun _ h => And.intro h.1 h.2.le
  obtain ⟨k,V,hk,s,hv',_,hz⟩ := extract_pieces ha hm hd' hb
  have hae := coincide_mean ha hk.tendsto_atTop hv hs hv'
  have heq := le_antisymm (show coeff p V ≤ coeff p T from
    le_of_not_gt fun h => by
      obtain ⟨b,h1,h2⟩ := exists_between h
      obtain ⟨n,hh,hh'⟩ := ((hz _ h2).and
        (hk.tendsto_atTop.eventually (hl.eventually_lt_const h1))).exists
      exact not_lt.mpr hh.le hh') (ht.2 V s.opt)
  refine ⟨V,⟨s.opt,fun W hw => heq.le.trans (ht.2 W hw)⟩,hae,
    le_antisymm (W_le s.opt ht.1 heq.le) (W_le ht.1 s.opt heq.ge),?_⟩
  rw [← heq] at hl
  exact fun hp _ hI => means_knots ha hm hd' s.opt hp hv hae hs hl hI

end Wits.Gaussian.V14

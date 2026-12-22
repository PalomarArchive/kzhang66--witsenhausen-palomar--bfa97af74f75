/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Penalties
public import Wits.Construction

@[expose] public section
/- A conditional reduction of Lemma 4.2, Theorem 4.1 and Corollary 4.4.
   This uses a whole family of real risks, not an assumption that streams
   dominate policies. Realizing the family and the finite scores for the
   Gaussian model remains a separate analytic and computational problem. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Wits.Search
set_option maxHeartbeats 500000

structure Family where
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  moment : Integrable (fun x : ℝ => x^2) μ
  K : ℝ
  hk : 0 < K
  D : ℝ
  hd : 0 < D
  R : Profile → ℝ → ℝ
  cont : ∀ a, Continuous (R a)
  nn : ∀ a v, 0 ≤ R a v
  at_zero : ∀ a, R a 0 ≤ K*D^2
  points : ℕ → ℝ

namespace Family
variable (f : Family)
def signal (a : Profile) := (exists_measurable_best f.hk (f.cont a) (f.nn a)).choose
def cost (a : Profile) (S : ℝ → ℝ) := ∫ x, row f.K (f.R a) x (S x) ∂f.μ
def feasible (a : Profile) (S : ℝ → ℝ) := Measurable S ∧
    Integrable (fun x => row f.K (f.R a) x (S x)) f.μ
def best (a : Profile) (S : ℝ → ℝ) := ∀ b V, f.feasible b V → f.cost a S ≤ f.cost b V

theorem signal_meas (a : Profile) : Measurable (f.signal a) :=
  (exists_measurable_best f.hk (f.cont a) (f.nn a)).choose_spec.1

theorem signal_last (a : Profile) (x : ℝ) : Last f.K (f.R a) x (f.signal a x) :=
  (exists_measurable_best f.hk (f.cont a) (f.nn a)).choose_spec.2 x

theorem at_signal (a : Profile) (x : ℝ) :
    row f.K (f.R a) x (f.signal a x) ≤ f.K * (x^2 + f.D^2) := by
  apply ((f.signal_last a x).1 0).trans
  unfold row
  linarith [f.at_zero a]

theorem signal_feasible (a : Profile) : f.feasible a (f.signal a) := by
  refine ⟨f.signal_meas a,?_⟩
  letI := f.prob
  have hg : Integrable (fun x => f.K*(x^2 + f.D^2)) f.μ :=
    (f.moment.add (integrable_const _)).const_mul _
  have hm : Measurable (fun x => row f.K (f.R a) x (f.signal a x)) :=
    (measurable_const.mul (((f.signal_meas a).sub measurable_id).pow_const 2)).add
      ((f.cont a).measurable.comp (f.signal_meas a))
  apply hg.mono' hm.aestronglyMeasurable
  refine .of_forall fun x => ?_
  have hn : 0 ≤ row f.K (f.R a) x (f.signal a x) :=
    add_nonneg (mul_nonneg f.hk.le (sq_nonneg _)) (f.nn _ _)
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact f.at_signal a x

theorem cheaper (a : Profile) {S : ℝ → ℝ} (h : f.feasible a S) :
    f.cost a (f.signal a) ≤ f.cost a S :=
  integral_mono (f.signal_feasible a).2 h.2 (fun x => (f.signal_last a x).1 _)

def tests : Tests where
  x := f.points
  K := f.K
  A := fun j => 2*|f.points j| + f.D
  pos := fun _ => add_pos_of_nonneg_of_pos (by positivity) f.hd
  R := f.R
  T := f.signal
  last := fun a j => f.signal_last a (f.points j)
  bound := fun a j => growth f.hk (f.nn _ _) f.hd.le (f.at_signal a (f.points j))
  base := fun a => f.cost a (f.signal a)

/-- The two comparisons in Lemma 4.2 within the represented family. -/
theorem within_family :
    (∀ r, f.cost (profile r) (f.signal (profile r)) ≤ f.tests.total r) ∧
    ∀ a S, f.feasible a S → ∃ r, profile r = a ∧ f.tests.total r ≤ f.cost a S := by
  refine ⟨f.tests.drop_penalties,fun a S hs => ?_⟩
  obtain ⟨r,hp,_,ht⟩ := f.tests.joint_representation a
  exact ⟨r,hp,ht.le.trans (f.cheaper a hs)⟩

/-- Corollary 4.4 with the feasible set restricted to the risk family.
    For a fixed represented receiver, the test is exact up to null sets. -/
theorem family_tests [NullSingletonClass f.μ] (d : Data) (h : d.F = f.tests.total)
    (a : Profile) (S : ℝ → ℝ) (hs : f.feasible a S) :
    f.best a S ↔ ∃ r, profile r = a ∧ S =ᵐ[f.μ] f.signal a ∧ ∀ q, d.pass q r := by
  constructor
  · intro hb
    obtain ⟨r,hp,ht⟩ := f.within_family.2 a S hs
    have he : S =ᵐ[f.μ] f.signal a := optimal_identification f.hk
      (fun x => (f.signal_last a x).1) hs.2 (f.signal_feasible a).2 (hb _ _ (f.signal_feasible a))
    refine ⟨r,hp,he,(d.all_tests r).mpr fun t => ?_⟩
    rw [h]
    exact ht.trans ((hb _ _ (f.signal_feasible (profile t))).trans (f.within_family.1 t))
  · rintro ⟨r,rfl,he,hr⟩ b V hv
    obtain ⟨t,_,ht⟩ := f.within_family.2 b V hv
    have ho := (d.all_tests r).mp hr t
    rw [h] at ho
    have hc : f.cost (profile r) S = f.cost (profile r) (f.signal (profile r)) := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]
    exact hc.le.trans ((f.within_family.1 r).trans (ho.trans ht))

/-- Cost guarantees for an external policy space. hcover asks for a
    represented receiver with some feasible signal no dearer than p.
    It does not require a description, a chosen signal or zero penalties. -/
theorem family_bounds (d : Data) (h : d.F = f.tests.total)
    {P : Type} (J : P → ℝ) (lift : Profile → P) (tables : ℕ → Bits → P)
    (hlift : ∀ a, J (lift a) = f.cost a (f.signal a))
    (hcover : ∀ p, ∃ a S, f.feasible a S ∧ f.cost a S ≤ J p)
    (himpl : ∀ q s, J (tables q s) ≤ d.scoreAt q s + η q/2) :
    ∃ r, Tendsto d.seq atTop (𝓝 r) ∧ d.best r ∧
      (∀ j, f.tests.V r j = f.signal (profile r) (f.points j)) ∧
      (∀ p, J (lift (profile r)) ≤ J p) ∧
      (∀ q, let L := d.z q - η q/2
            let U := d.z q + 7*η q/2
            L ≤ J (lift (profile r)) ∧ J (lift (profile r)) ≤ J (tables q (d.seq (q+1))) ∧
              J (tables q (d.seq (q+1))) ≤ U ∧ U-L ≤ (1/2:ℝ)^(q+1)) ∧
      Tendsto (fun q => J (tables q (d.seq (q+1)))) atTop (𝓝 (J (lift (profile r)))) := by
  have hd (r : Bits) : J ((lift ∘ profile) r) ≤ d.F r := by
    rw [h,Function.comp_apply,hlift]
    exact f.within_family.1 r
  have hc (p : P) : ∃ r, d.F r ≤ J p := by
    obtain ⟨a,S,hs,hp⟩ := hcover p
    obtain ⟨r,_,hr⟩ := f.within_family.2 a S hs
    rw [h]
    exact ⟨r,hr.trans hp⟩
  obtain ⟨r,ht,hb,_,ho,hq,hl⟩ := d.global_bounds J _ tables hd hc himpl
  obtain ⟨s,hs,_,_,hv⟩ := f.tests.search_largest d h
  have he := tendsto_nhds_unique ht hs
  subst s
  exact ⟨r,ht,hb,hv,ho,hq,hl⟩
end Family
end Wits.Search

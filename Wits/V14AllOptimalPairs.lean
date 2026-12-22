/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Theorem31

@[expose] public section

/- Unnumbered corollary following Theorem 3.1. Stage n corresponds to q = n+1.
   The prefix representative is padded with zeros. The two components of
   a policy class are taken modulo the source law and Lebesgue measure. -/
open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.AllPairs
open Parameters Search
set_option autoImplicit false

def minimizers (p : Parameters) : Set Bits := {r | ∀ s, p.F r ≤ p.F s}

def cylinder (e : Data) (n : ℕ) (π : Bits) : Set Bits :=
  {r | trunc (e.width n) r = π}

def survivors (e : Data) : Set Bits :=
  ⋂ n : ℕ, ⋃ π ∈ retained e n, cylinder e n π

theorem prefix_identity (p : Parameters) (e : Data) (he : e.F = p.F) :
    minimizers p = survivors e := by
  ext r
  change (∀ s, p.F r ≤ p.F s) ↔ _
  rw [← he]
  change e.best r ↔ _
  rw [← e.all_tests r]
  simp only [survivors, mem_iInter, mem_iUnion, cylinder, mem_setOf_eq]
  constructor
  · intro h n
    exact ⟨_, retained_trunc e (h n), rfl⟩
  · intro h n
    obtain ⟨π, hp, heq⟩ := h n
    have ht := hp.2
    unfold Data.pass Data.scoreAt at ht ⊢
    rw [hp.1] at ht
    rw [heq]
    exact ht

abbrev Law := ℝ → ℝ
def policyClass (p : Parameters) (s h : Law) : Set (Law × Law) :=
  {z | z.1 =ᵐ[p.source] s ∧ z.2 =ᵐ[volume] h}

def optima (p : Parameters) : Set (Set (Law × Law)) :=
  {c | ∃ s h, Admissible p.source s h ∧ p.cost s h = p.optimum ∧ policyClass p s h = c}

def decode (p : Parameters) (r : Bits) := policyClass p (p.T r) (p.d r)

theorem pair_identity (p : Parameters) :
    optima p = decode p '' minimizers p := by
  ext c
  constructor
  · rintro ⟨s,h,ha,ho,rfl⟩
    have hc : p.cost s h ≤ p.k^2*p.σ^2 :=
      ho.le.trans ((cost_lower p.Kpos p.zero_policy.1).trans_eq p.zero_policy.2)
    obtain ⟨r,hd,hf,hb,hh⟩ := p.represented ha hc
    have hl := (p.decoded r).2.2
    have hm : p.F r = p.optimum :=
      le_antisymm (hb.trans (hh.trans ho.le)) (hl.trans hf.ge)
    have hr : h =ᵐ[volume] p.d r := by
      rw [hd]
      exact (refit_eq p.source_moment.1 ha _).mp
        (le_antisymm (ho.le.trans (hm.ge.trans hb)) hh)
    have hu : Admissible p.source s (p.d r) := by
      rw [hd]
      exact fitted_admissible p.source_moment.1 ha
    have hv := (p.decoded r).1
    have hj : p.cost s (p.d r) ≤ p.cost (p.T r) (p.d r) := by
      rw [← hf,hm,← ho,hd]
      exact hh
    have hs := optimal_identification p.Kpos (fun x => (p.signal_last r x).1)
      (row_int hu _) (row_int hv _) ((J_row hu _).ge.trans (hj.trans (J_row hv _).le))
    refine ⟨r,(p.best_iff r).mpr hm,?_⟩
    ext z
    exact ⟨fun h => ⟨h.1.trans hs.symm,h.2.trans hr.symm⟩,
           fun h => ⟨h.1.trans hs,h.2.trans hr⟩⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨ha,hf,hl⟩ := p.decoded r
    exact ⟨_,_,ha,le_antisymm (hf.trans ((p.best_iff r).mp hr).le) hl,rfl⟩

theorem characterization {p : Parameters} {a : Oracle.Plant} (m : Oracle.Matches a p) :
    minimizers p.orderedModel = survivors (Oracle.output m).e ∧
    optima p.orderedModel = decode p.orderedModel '' minimizers p.orderedModel :=
  ⟨prefix_identity _ _ (Oracle.output m).obj, pair_identity _⟩

theorem all_parameters (k σ : ℝ) (hk : 0 < k) (hs : 0 < σ) :
    let p : Parameters := ⟨k,σ,hk,hs,RationalOrder.states⟩
    ∃ a : Oracle.Plant, ∃ m : Oracle.Matches a p,
      minimizers p.orderedModel = survivors (Oracle.output m).e ∧
      optima p.orderedModel = decode p.orderedModel '' minimizers p.orderedModel := by
  intro p
  obtain ⟨f,hf⟩ := name_exists k
  obtain ⟨g,hg⟩ := name_exists σ
  let m := Oracle.entered p (fun n => f (n+1)) (fun n => g (n+1)) (shift_name hf) (shift_name hg)
  exact ⟨_,m,characterization m⟩

#check characterization
#print axioms prefix_identity
#print axioms pair_identity
#print axioms characterization
#check all_parameters
#print axioms all_parameters
end Wits.Gaussian.V14.AllPairs

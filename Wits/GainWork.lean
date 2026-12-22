/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainSeries

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
variable {p : Parameters} {S h : ℝ → ℝ}

def work (p : Parameters) (S : ℝ → ℝ) (x : ℝ) :=
  dens p x * p.excess (p.fit S) x (S x)

theorem work_estimate (ha : Admissible p.source S h) :
    Integrable (work p S) ∧ (∀ x, 0 ≤ work p S x) ∧
    (∫ x, work p S x) ≤ p.cost S h - p.optimum := by
  obtain ⟨T,hT,hT',he⟩ := excess_formula p.Kpos p.source_moment.1 ha
  have hf : Admissible p.source S (p.fit S) := fitted_admissible p.source_moment.1 ha
  let C := fun t => row (p.k^2) (R (p.fit S)) t (S t) - row (p.k^2) (R (p.fit S)) t (T t)
  have hi : Integrable C p.source := (row_int hf _).sub (row_int hT' _)
  have hw : work p S = fun x => dens p x*C x := by
    ext x
    have hm : p.minimum (p.fit S) x = row (p.k^2) (R (p.fit S)) x (T x) := by
      apply IsLeast.csInf_eq
      exact ⟨mem_range_self _,by rintro _ ⟨v,rfl⟩;exact (hT x).1 v⟩
    rw [work,excess,hm]
  rw [hw]
  obtain ⟨hi',he'⟩ := to_density hi
  exact ⟨hi',fun x => mul_nonneg (gaussianPDFReal_nonneg ..) (sub_nonneg.mpr ((hT x).1 _)),
    he'.le.trans (he.trans (sub_le_sub (refit p.source_moment.1 ha _) le_rfl))⟩

theorem density_cap (p : Parameters) (x : ℝ) : |dens p x| ≤ p.maxDensity := by
  rw [abs_of_nonneg (show 0 ≤ dens p x from gaussianPDFReal_nonneg ..)]
  simp only [dens,gaussianPDFReal,NNReal.coe_mk,sub_zero,maxDensity]
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

open Trace
theorem local_lower {T : ℝ → ℝ} (ht : T ∈ p.canonical) (c : jumps T)
    {U : ℕ → ℝ → ℝ} (hu : Loc2 (fun n => p.excess (p.fit (U n))) (p.excess (p.fit T)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x v, |x-c.1| < δ →
      v ∈ Icc (leftSignal T c.1) (T c.1) →
      charge p T c.1 v - ε ≤ dens p x * p.excess (p.fit (U n)) x v := by
  let M := |c.1|+1+|leftSignal T c.1|+|T c.1|
  let D := Icc (c.1-1) (c.1+1) ×ˢ Icc (leftSignal T c.1) (T c.1)
  have hd : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hw := hd.uniformContinuousOn_of_continuous (charge_cont ht).continuousOn
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hw (ε/2) (by positivity)
  refine ⟨min δ 1,by positivity,?_⟩
  have hm := p.maxDensity_nn
  filter_upwards [hu M (ε/2/(1+p.maxDensity)) (by positivity)] with n hn
  intro x v hx hv
  obtain ⟨hx1,hx2⟩ := lt_min_iff.mp hx
  have h1 : |x| ≤ M := by
    have ht' := abs_add_le (x-c.1) c.1
    rw [sub_add_cancel] at ht'
    unfold M; linarith [abs_nonneg (leftSignal T c.1),abs_nonneg (T c.1)]
  have h2 : |v| ≤ M := by
    unfold M; apply abs_le.mpr
    constructor
    · linarith [hv.1,neg_le_abs (leftSignal T c.1),abs_nonneg (T c.1),abs_nonneg c.1]
    · linarith [hv.2,le_abs_self (T c.1),abs_nonneg (leftSignal T c.1),abs_nonneg c.1]
  have h3 : (x,v) ∈ D :=
    ⟨⟨by linarith [(abs_lt.mp hx2).1],by linarith [(abs_lt.mp hx2).2]⟩,hv⟩
  have h4 : (c.1,v) ∈ D := ⟨⟨by linarith,by linarith⟩,hv⟩
  have hh := hclose (x := (x,v)) h3 (y := (c.1,v)) h4 (by
    simpa only [Prod.dist_eq,dist_self,max_lt_iff,Real.dist_eq] using And.intro hx1 hδ)
  change dist (charge p T x v) (charge p T c.1 v) < _ at hh
  rw [Real.dist_eq,charge_eq ht x v] at hh
  have h5 := mul_le_mul (le_trans (density_cap p x) (show p.maxDensity ≤ 1+p.maxDensity by linarith))
    (hn x v h1 h2).le (abs_nonneg _) (by positivity)
  rw [mul_div_cancel₀ _ (by positivity : 1+p.maxDensity ≠ 0),← abs_mul] at h5
  linarith only [(abs_le.mp h5).1,(abs_lt.mp hh).1]

end Wits.Gaussian.Gain

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Inline569
public import Wits.Entire
public import Wits.WeakLaw
public import Wits.Transfer

@[expose] public section

/- v14 line 569. The receiver can agree at some observations, but
   for distinct signal laws the agreement points are isolated. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inline569
open Parameters
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600

variable {p : Parameters} {S T : ℝ → ℝ}

/-- Analyticity needs only measurability of the signal. -/
theorem analytic_obs (p : Parameters) (h : Measurable S) (y : ℝ) :
    AnalyticAt ℝ (p.obs S) y := by
  let μ := p.source.map S
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance
  have ha : AnalyticAt ℝ (complexZ μ) (Complex.ofRealCLM y) :=
    ((complexZ_entire μ).analyticAt (y:ℂ)).restrictScalars
  have he : Z μ = Complex.reCLM ∘ complexZ μ ∘ Complex.ofRealCLM := by
    funext v
    exact (congrArg Complex.re (complexZ_real μ v)).symm
  change AnalyticAt ℝ (density μ) y
  rw [show density μ = fun x => unitFactor * Z μ x from funext (density_eq μ)]
  apply analyticAt_const.mul
  rw [he]
  exact (Complex.reCLM.analyticAt _).comp (ha.comp (Complex.ofRealCLM.analyticAt _))

theorem pos_obs (p : Parameters) (h : Measurable S) (y : ℝ) :
    0 < p.obs S y := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ:=p.source) h.aemeasurable).mpr inferInstance
  exact density_pos _ _

theorem fit_score (p : Parameters) (h : Measurable S) (y : ℝ) :
    p.fit S y = y + deriv (p.obs S) y / p.obs S y := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ:=p.source) h.aemeasurable).mpr inferInstance
  exact score_normalized _ _

theorem analytic_fit (p : Parameters) (h : Measurable S) :
    AnalyticOnNhd ℝ (p.fit S) univ := by
  rw [show p.fit S = fun t => t + deriv (p.obs S) t / p.obs S t from funext (fit_score p h)]
  intro y _
  have ha := analytic_obs p h y
  exact analyticAt_id.add (ha.deriv.div ha (pos_obs p h y).ne')

/-- In each punctured neighborhood, all sufficiently nearby readings distinguish
    two nonidentical fitted receivers. -/
theorem isolated (h : Measurable S) (g : Measurable T) (hne : p.fit S ≠ p.fit T)
    (y : ℝ) : ∀ᶠ z in 𝓝[≠] y, p.fit S z ≠ p.fit T z := by
  exact not_frequently.mp (fun he =>
    hne ((analytic_fit p h).eq_of_frequently_eq (analytic_fit p g) he))

theorem finite_compact (h : Measurable S) (g : Measurable T) (hne : p.fit S ≠ p.fit T)
    {K : Set ℝ} (hc : IsCompact K) :
    {y ∈ K | p.fit S y = p.fit T y}.Finite := by
  by_contra hi
  obtain ⟨z,_,hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi hc (fun _ hx => hx.1)
  obtain ⟨y,⟨hy,_,he⟩,ht⟩ := ((accPt_iff_frequently.mp hz).and_eventually
    (eventually_nhdsWithin_iff.mp (isolated h g hne z))).exists
  exact ht hy he

theorem finite_interval (h : Measurable S) (g : Measurable T) (hne : p.fit S ≠ p.fit T)
    (a b : ℝ) : {y ∈ Icc a b | p.fit S y = p.fit T y}.Finite :=
  finite_compact h g hne isCompact_Icc

theorem countable_coincidences (h : Measurable S) (g : Measurable T) (hne : p.fit S ≠ p.fit T) :
    {y | p.fit S y = p.fit T y}.Countable := by
  have he := Set.countable_iUnion
    (fun n : ℕ => (finite_interval h g hne (-(n:ℝ)) (n:ℝ)).countable)
  apply he.mono
  intro y hy
  obtain ⟨n,hn⟩ := exists_nat_gt |y|
  exact mem_iUnion.mpr ⟨n,abs_le.mp hn.le,hy⟩

theorem unequal_ae (h : Measurable S) (g : Measurable T) (hne : p.fit S ≠ p.fit T)
    (μ : Measure ℝ) [NullSingletonClass μ] : ∀ᵐ y ∂μ, p.fit S y ≠ p.fit T y := by
  simpa only [ae_iff,ne_eq,not_not] using (countable_coincidences h g hne).measure_zero μ

theorem discrete_coincidences (h : Measurable S) (g : Measurable T)
    (hne : p.fit S ≠ p.fit T) :
    DiscreteTopology {y | p.fit S y = p.fit T y} := by
  apply discreteTopology_subtype_iff.mpr
  intro x _
  rw [inf_principal_eq_bot]
  exact isolated h g hne x

theorem law_prob (p : Parameters) (h : Measurable S) : IsProbabilityMeasure (p.law id S) :=
  (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun w : ℝ × ℝ => S w.1 + id w.2) from
      (h.comp measurable_fst).add measurable_snd).aemeasurable).mpr inferInstance

theorem obs_den (p : Parameters) (h : Measurable S) (y : ℝ) :
    p.obs S y = Transfer.den p.source S y := by
  unfold Parameters.obs density
  rw [integral_map h.aemeasurable
    (by apply Continuous.aestronglyMeasurable; unfold gaussianPDFReal; fun_prop)]
  rfl

theorem law_integral (p : Parameters) (h : Measurable S) {A : Set ℝ} (hA : MeasurableSet A) :
    (p.law id S).real A = ∫ y, A.indicator (fun _ => (1:ℝ)) y * p.obs S y := by
  let g := A.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hA
  have hm : Measurable (Transfer.obs S) := by unfold Transfer.obs;fun_prop
  have hi : Integrable (fun w => g (Transfer.obs S w)) (p.source.prod noise) := by
    apply (integrable_const 1).mono' (hg.comp hm).aestronglyMeasurable
    filter_upwards with w
    by_cases hx : Transfer.obs S w ∈ A <;> simp [g,hx]
  rw [← integral_indicator_one hA]
  change (∫ y, g y ∂(p.source.prod noise).map (Transfer.obs S)) = _
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable,Transfer.obs_eq h hg hi]
  exact integral_congr_ae (.of_forall fun y => by dsimp only; rw [obs_den p h])

theorem obs_unit (p : Parameters) (h : Measurable S) : (∫ y, p.obs S y) = 1 := by
  letI := law_prob p h
  simpa only [indicator_univ,one_mul,probReal_univ] using
    (law_integral p h MeasurableSet.univ).symm

theorem obs_of_fit (h : Measurable S) (g : Measurable T) (he : p.fit S = p.fit T) :
    p.obs S = p.obs T := by
  have hs (x : ℝ) := (analytic_obs p h x).differentiableAt
  have ht (x : ℝ) := (analytic_obs p g x).differentiableAt
  have hd : Differentiable ℝ (fun y => p.obs S y / p.obs T y) :=
    fun x => (hs x).div (ht x) (pos_obs p g x).ne'
  have hz (x : ℝ) : deriv (fun y => p.obs S y / p.obs T y) x = 0 := by
    have ha := congrFun he x
    rw [fit_score p h,fit_score p g,add_right_inj,
      div_eq_div_iff (pos_obs p h x).ne' (pos_obs p g x).ne'] at ha
    rw [deriv_fun_div (hs x) (ht x) (pos_obs p g x).ne',ha,mul_comm (deriv _ _),sub_self,zero_div]
  let c := p.obs S 0 / p.obs T 0
  have ha : p.obs S = fun x => c * p.obs T x := by
    funext x
    exact (div_eq_iff (pos_obs p g x).ne').mp (is_const_of_deriv_eq_zero hd hz x 0)
  have hc := obs_unit p h
  rw [ha,integral_const_mul,obs_unit p g,mul_one] at hc
  rw [ha,hc]
  simp

theorem law_of_fit (h : Measurable S) (g : Measurable T) (he : p.fit S = p.fit T) :
    p.source.map S = p.source.map T := by
  apply p.deconvolution h g
  letI := law_prob p h
  letI := law_prob p g
  apply Measure.ext
  intro A hA
  have hx : (p.law id S).real A = (p.law id T).real A := by
    rw [law_integral p h hA,law_integral p g hA,obs_of_fit h g he]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hx

theorem fit_iff_law (p : Parameters) (h : Measurable S) (g : Measurable T) :
    p.fit S = p.fit T ↔ p.source.map S = p.source.map T := by
  refine ⟨law_of_fit h g,fun he => ?_⟩
  exact congrArg post he

/-- A nondecreasing real map is determined almost everywhere by its distribution.
    No continuity of the signal or atomlessness of the input is required. -/
theorem monotone_ae_of_map_eq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : Monotone S) (g : Monotone T) (he : μ.map S = μ.map T) : S =ᵐ[μ] T := by
  have hr (q : ℚ) : ∀ᵐ x ∂μ, S x < (q:ℝ) ↔ T x < (q:ℝ) := by
    let A := S ⁻¹' Iio (q:ℝ)
    let B := T ⁻¹' Iio (q:ℝ)
    have ha : IsLowerSet A := fun _ _ hxy hA => (h hxy).trans_lt hA
    have hb : IsLowerSet B := fun _ _ hxy hB => (g hxy).trans_lt hB
    have hc : μ A = μ B := by
      unfold A B
      rw [← Measure.map_apply h.measurable measurableSet_Iio,
        ← Measure.map_apply g.measurable measurableSet_Iio,he]
    have eq : A =ᵐ[μ] B := by
      rcases ha.total hb with h₁|h₂
      · exact ae_eq_of_subset_of_measure_ge h₁ hc.ge
          (h.measurable measurableSet_Iio).nullMeasurableSet (measure_ne_top _ _)
      exact (ae_eq_of_subset_of_measure_ge h₂ hc.le
        (g.measurable measurableSet_Iio).nullMeasurableSet (measure_ne_top _ _)).symm
    filter_upwards [eq] with x hx
    exact hx
  filter_upwards [ae_all_iff.mpr hr] with x hx
  rcases lt_trichotomy (S x) (T x) with hl|heq|hr'
  · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hl
    exact (lt_asymm h₂ ((hx q).mp h₁)).elim
  · exact heq
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hr'
  exact (lt_asymm h₂ ((hx q).mpr h₁)).elim

theorem monotone_fit_iff (p : Parameters) (h : Monotone S) (g : Monotone T) :
    p.fit S = p.fit T ↔ S =ᵐ[p.source] T := by
  rw [fit_iff_law p h.measurable g.measurable]
  exact ⟨monotone_ae_of_map_eq h g,Measure.map_congr⟩

theorem monotone_fit_ne (h : Monotone S) (g : Monotone T)
    (hp : 0 < p.source {x | S x ≠ T x}) : p.fit S ≠ p.fit T := by
  intro he
  exact hp.ne' (ae_iff.mp ((monotone_fit_iff p h g).mp he))

/-- Corrected form of line 569. If the two monotone signals differ on a set of positive
    source probability, their conditional means differ except at isolated observations. -/
theorem monotone_change (h : Monotone S) (g : Monotone T)
    (hp : 0 < p.source {x | S x ≠ T x}) :
    p.fit S ≠ p.fit T ∧ DiscreteTopology {y | p.fit S y = p.fit T y} ∧
    (∀ a b, {y ∈ Icc a b | p.fit S y = p.fit T y}.Finite) ∧
    (∀ᵐ y : ℝ, p.fit S y ≠ p.fit T y) := by
  have hn := monotone_fit_ne h g hp
  exact ⟨hn,discrete_coincidences h.measurable g.measurable hn,
    finite_interval h.measurable g.measurable hn,unequal_ae h.measurable g.measurable hn volume⟩

theorem change_of_law (hs : V11.Signal p S) (ht : V11.Signal p T)
    (hl : p.source.map S ≠ p.source.map T) :
    DiscreteTopology {y | p.fit S y = p.fit T y} ∧
    (∀ K : Set ℝ, IsCompact K → {y ∈ K | p.fit S y = p.fit T y}.Finite) ∧
    (∀ μ : Measure ℝ, NullSingletonClass μ → ∀ᵐ y ∂μ, p.fit S y ≠ p.fit T y) := by
  have hn := mt (law_of_fit hs.1 ht.1) hl
  exact ⟨discrete_coincidences hs.1 ht.1 hn,
    fun _ hc => finite_compact hs.1 ht.1 hn hc,
    fun μ _ => unequal_ae hs.1 ht.1 hn μ⟩

/-- For every radius, an admissible local change whose two receivers agree at zero
    but differ in a deleted neighborhood of zero and almost everywhere. -/
theorem identity_change_isolated (p : Parameters) {a : ℝ} (ha : 0 < a) :
    ∃ S : ℝ → ℝ, Continuous S ∧ StrictMono S ∧ (∀ x, S (-x) = -S x) ∧
      (∀ x, a ≤ |x| → S x = x) ∧ 0 < p.source {x | S x ≠ x} ∧
      Admissible p.source id (p.fit id) ∧ Admissible p.source S (p.fit S) ∧
      p.fit S 0 = p.fit id 0 ∧ p.fit id 0 = 0 ∧
      (∀ᶠ y in 𝓝[≠] (0:ℝ), p.fit S y ≠ p.fit id y) ∧
      (∀ b c, {y ∈ Icc b c | p.fit S y = p.fit id y}.Finite) ∧
      (∀ᵐ y : ℝ, p.fit S y ≠ p.fit id y) := by
  obtain ⟨S,hc,hm,ho,hx,hp,hlt,hi,hs,he,h₀⟩ := identity_change p ha
  have hp' : 0 < p.source {x | S x ≠ id x} :=
    hp.trans_le (measure_mono (fun x h => (hlt x h).ne))
  obtain ⟨hn,_,hf,hg⟩ := monotone_change hm.monotone monotone_id hp'
  exact ⟨S,hc,hm,ho,hx,hp',hi,hs,he,h₀,isolated hc.measurable measurable_id hn 0,hf,hg⟩

end Wits.Gaussian.V14.Inline569

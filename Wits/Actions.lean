/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Model
public import Wits.Search

@[expose] public section
/- Full sequence implications used on pp. 10–12. Input approximation
   hypotheses are kept explicit in each theorem. -/
open MeasureTheory Topology Filter Set
noncomputable section
namespace Wits.Actions
set_option maxHeartbeats 500000

theorem unique_limit {v : ℕ → ℝ} {a M : ℝ} {G : ℝ → ℝ}
    (hg : Continuous G) (hz : ∀ x, G x ≤ 0 → x = a)
    (hv : ∀ᶠ n in atTop, |v n| ≤ M)
    (he : ∀ ε > 0, ∀ᶠ n in atTop, G (v n) < ε) :
    Tendsto v atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := Icc (-M) M ∩ {x | ε ≤ dist x a}
  have hk : IsCompact A := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  by_cases hn : A.Nonempty
  · obtain ⟨b,hb,hb'⟩ := hk.exists_isMinOn hn hg.continuousOn
    have hpos : 0 < G b := by
      by_contra! h
      have : ε ≤ dist b a := hb.2
      rw [hz b h,dist_self] at this
      linarith
    filter_upwards [hv,he _ hpos] with n h g
    by_contra! hh
    exact (not_le_of_gt g) (hb' (show v n ∈ A from ⟨abs_le.mp h,hh⟩))
  · filter_upwards [hv] with n h
    by_contra! hh
    exact hn ⟨v n,abs_le.mp h,hh⟩

theorem uniform_row_to_action {v : ℕ → ℝ} {a M : ℝ} {G : ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    (hg : Continuous G) (hz : ∀ x, G x ≤ 0 → x = a)
    (hv : ∀ᶠ n in atTop, |v n| ≤ M)
    (he : ∀ ε > 0, ∀ᶠ n in atTop, g n (v n) < ε)
    (hu : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |x| ≤ M → |G x - g n x| < ε) :
    Tendsto v atTop (𝓝 a) := by
  apply unique_limit hg hz hv
  intro ε hε
  filter_upwards [hv,he (ε/2) (by positivity),hu (ε/2) (by positivity)] with n h1 h2 h3
  linarith [(abs_lt.mp (h3 (v n) h1)).2]

theorem receiver_at_moving_input {v : ℕ → ℝ} {a : ℝ} {h : ℝ → ℝ} {d : ℕ → ℝ → ℝ}
    (hc : Continuous h) (ha : Tendsto v atTop (𝓝 a))
    (he : ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |x| ≤ M → |d n x-h x| < ε) :
    Tendsto (fun n => d n (v n)) atTop (𝓝 (h a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h1 := Metric.tendsto_nhds.mp ((hc.tendsto a).comp ha) (ε/2) (by positivity)
  have h2 := ha.abs.eventually_lt_const (show |a| < |a|+1 by linarith)
  filter_upwards [h1,h2,he (|a|+1) (ε/2) (by positivity)] with n hg hv hd
  have h3 := hd (v n) hv.le
  rw [← Real.dist_eq] at h3
  change dist (h (v n)) (h a) < _ at hg
  linarith [dist_triangle (d n (v n)) (h (v n)) (h a)]

theorem joint_mse {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {V : ℕ → Ω → ℝ} {T Z : Ω → ℝ} {h : ℝ → ℝ} {d : ℕ → ℝ → ℝ}
    (hc : Continuous h) (ha : ∀ᵐ x ∂μ, Tendsto (fun n => V n x) atTop (𝓝 (T x)))
    (he : ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |x| ≤ M → |d n x-h x| < ε)
    (hm : ∀ n, Measurable (V n)) (ht : Measurable T) (hz : Measurable Z) (hd : ∀ n, Measurable (d n))
    {b : Ω → ℝ} (hb : Integrable b μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, (V n x-T x)^2 + (d n (V n x+Z x)-h (T x+Z x))^2 ≤ b x) :
    Tendsto (fun n => ∫ x, (V n x-T x)^2+(d n (V n x+Z x)-h (T x+Z x))^2 ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero Ω ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence b ?_ hb ?_ ?_
  · intro n
    exact (((((hm n).sub ht).pow_const 2).add
      ((((hd n).comp ((hm n).add hz)).sub (hc.measurable.comp (ht.add hz))).pow_const 2))).aestronglyMeasurable
  · intro n
    filter_upwards [hdom n] with x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  · filter_upwards [ha] with x hx
    have h' := receiver_at_moving_input hc (hx.add_const (Z x)) he
    simpa using (((hx.sub_const (T x)).pow 2).add ((h'.sub_const (h (T x+Z x))).pow 2))

def average (x t : ℝ) (T : ℝ → ℝ) := (∫ u in x..x+t, T u-u) / t

theorem average_bounds {T : ℝ → ℝ} (hm : Monotone T) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    T x - (x+t) ≤ average x t T ∧ average x t T ≤ T (x+t)-x := by
  have h : x ≤ x+t := by linarith
  have hi : IntervalIntegrable (fun u => T u-u) volume x (x+t) :=
    hm.intervalIntegrable.sub (continuous_id.intervalIntegrable _ _)
  have h1 := intervalIntegral.integral_mono_on (f := fun _ => T x-(x+t)) h
    intervalIntegrable_const hi (fun z hz => by linarith [hm hz.1,hz.2])
  have h2 := intervalIntegral.integral_mono_on (g := fun _ => T (x+t)-x) h
    hi intervalIntegrable_const (fun z hz => by linarith [hm hz.2,hz.1])
  rw [intervalIntegral.integral_const,smul_eq_mul] at h1 h2
  unfold average
  exact ⟨(le_div_iff₀ ht).mpr (by linarith),(div_le_iff₀ ht).mpr (by linarith)⟩

theorem right_average {T : ℝ → ℝ} (hm : Monotone T) (x : ℝ)
    (hr : Tendsto T (𝓝[>] x) (𝓝 (T x))) :
    Tendsto (fun j : ℕ => average x ((1/2)^j) T) atTop (𝓝 (T x-x)) := by
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have hs : Tendsto (fun j : ℕ => x+(1/2)^j) atTop (𝓝 x) := by simpa using hh.const_add x
  have hu := hr.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hs,.of_forall (fun j => show x < x+(1/2:ℝ)^j by exact lt_add_of_pos_right _ (by positivity))⟩)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hs.const_sub (T x)) (hu.sub_const x)
    (fun j => (average_bounds hm x (by positivity : (0:ℝ)<(1/2)^j)).1)
    (fun j => (average_bounds hm x (by positivity : (0:ℝ)<(1/2)^j)).2)

theorem inner_average {V : ℕ → ℝ → ℝ} {T : ℝ → ℝ} (x t : ℝ)
    (hv : ∀ n, Measurable (V n)) (ha : ∀ᵐ z ∂volume, Tendsto (fun n => V n z) atTop (𝓝 (T z)))
    {b : ℝ → ℝ} (hb : Continuous b) (hg : ∀ n z, |V n z-z| ≤ b z) :
    Tendsto (fun n => average x t (V n)) atTop (𝓝 (average x t T)) := by
  unfold average
  apply Filter.Tendsto.div_const
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence b _
    _ (hb.intervalIntegrable _ _)
  · exact ha.mono fun z hz _ => hz.sub_const z
  · exact .of_forall fun n => ((hv n).sub measurable_id).aestronglyMeasurable
  · exact .of_forall fun n => .of_forall fun z _ => by rw [Real.norm_eq_abs]; exact hg n z

end Wits.Actions

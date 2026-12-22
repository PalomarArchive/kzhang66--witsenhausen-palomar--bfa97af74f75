/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteSaving

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
variable {p : Parameters} {T h : ℝ → ℝ}

theorem score_cont (hp : Policy p T h) : Continuous (score p T h) := by
  rw [continuous_iff_continuousAt]
  intro x
  let L (y : ℝ) := score p T h x - p.k^2*|x-y| *(|x|+|y|+2*(2*|y|+2*p.σ))
  have hL : Tendsto L (𝓝 x) (𝓝 (score p T h x)) := by
    have hc : Continuous L := by unfold L;fun_prop
    simpa [L] using hc.tendsto x
  have hU : Continuous (fun y => row (p.k^2) (R h) y (T x)) := by unfold row;fun_prop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL (hU.tendsto x) ?_ (fun y => hp.opt y (T x))
  intro y
  have hh : |x+y-2*T y| ≤ |x|+|y|+2*(2*|y|+2*p.σ) := by
    have he := abs_sub (x+y) (2*T y)
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at he
    linarith only [he,hp.sig y,abs_add_le x y]
  have hh' : p.k^2*(x-y)*(x+y-2*T y) ≤ p.k^2*|x-y| *(|x|+|y|+2*(2*|y|+2*p.σ)) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg p.k)]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have he := hp.opt x (T y)
  unfold L score row at *
  linarith only [he,hh']

theorem bounded_record (hp : Policy p T h) (hk : p.k ≤ 0.21) (hd : rate p ≤ 0.0402) :
    ∃ M : ℝ, ∀ x ≥ 0, recordValue p T h x ≤ M := by
  obtain ⟨b,t,hg⟩ := design_exists (rate_pos p) hd
  obtain ⟨w,hw,hw',ht⟩ := budget_use p hg.extra
  have ha := mass_dominates p ht (∫ a, charge p * budget p w a ∂p.source.prod noise)
  have hs := (constants hg).1
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    ((ha.and (gain_large hg p.Kpos)).and (eventually_ge_atTop (2*p.σ/slope (rate p))))
  let M := max 0 B
  have hc : Continuous (recordValue p T h) :=
    (score_cont hp).sub (by fun_prop)
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (le_max_left (0:ℝ) B)) hc.continuousOn
  refine ⟨max 0 (recordValue p T h y),fun x hx => ?_⟩
  obtain ⟨r,hr,hr'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx) hc.continuousOn
  apply (show recordValue p T h x ≤ recordValue p T h r from hr' (right_mem_Icc.mpr hx)).trans
  rcases le_or_gt r M with hu|hu
  · exact (show recordValue p T h r ≤ recordValue p T h y from hy ⟨hr.1,hu⟩).trans (le_max_right _ _)
  by_contra! hn
  obtain ⟨⟨hs1,hs2⟩,hs3⟩ := hB r ((le_max_right _ _).trans hu.le)
  exact (not_le.mpr hs1) (record_compare hp hk hg hw hw' hr.1
    ((div_le_iff₀ hs).mp hs3 |>.trans_eq (mul_comm _ _))
    (fun z hz => hr' ⟨hz.1,hz.2.trans hr.2⟩)
    ((le_max_left _ _).trans hn.le) hs2)

theorem tail_cone (hp : Policy p T h) (hk : p.k ≤ 0.21) (hd : rate p ≤ 0.0402) :
    ∀ᶠ x : ℝ in atTop,
      score p T h x ≤ p.k^2*(cone (rate p))^2*x^2 ∧
      |T x - x| ≤ cone (rate p)*x ∧
      R h (T x) ≤ (p.k * cone (rate p)*x)^2 := by
  obtain ⟨M,hM⟩ := bounded_record hp hk hd
  have h0 := rate_pos p
  have h1 : 0 < p.k^2*(cone (rate p)^2-rate p^2) :=
    mul_pos p.Kpos (sub_pos.mpr (pow_lt_pow_left₀ (by unfold cone;linarith) h0.le (by decide)))
  filter_upwards [quadratic_wins h1 0 M,eventually_ge_atTop (0:ℝ)] with x hg hx
  have h2 := hM x hx
  unfold recordValue at h2
  have h3 : score p T h x ≤ p.k^2*cone (rate p)^2*x^2 := by linarith only [hg,h2]
  refine ⟨h3,?_,?_⟩
  · apply le_of_sq_le_sq _ (by unfold cone;positivity)
    rw [sq_abs]
    apply le_of_mul_le_mul_left _ p.Kpos
    unfold score row at h3
    linarith only [h3,R_nn h (T x)]
  unfold score row at h3
  linarith only [h3,mul_nonneg p.Kpos.le (sq_nonneg (T x-x))]
end Wits.Gaussian.Remote

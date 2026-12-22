/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11Extrema

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

variable {D : Statistic} {m r δ t : ℝ}

theorem score_bound (hd : controlled p D c) (ht : 0 < t) (hu : t ≤ radius p)
    (hT : Admissible p.source T h)
    (he : t * (r + c + 2*p.optimum/p.k^2) ≤ δ/2)
    (hb : p.optimum+δ ≤ p.cost T h) :
    p.optimum+t*r ≤ p.cost T h+t*D T := by
  have hc : p.optimum ≤ p.cost T h := cost_lower p.Kpos hT
  have hf : fittedCost p T ≤ p.cost T h := refit p.source_moment.1 hT _
  have h1 : -D T ≤ c+2*p.cost T h/p.k^2 :=
    (neg_le_abs _).trans ((hd.2 _ (signal_sq hT)).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) p.Kpos.le)))
  have h2 : t*(2*(p.cost T h-p.optimum)/p.k^2) ≤ (p.cost T h-p.optimum)/2 := by
    apply le_trans (mul_le_mul_of_nonneg_right (le_min_iff.mp hu).2
      (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hc)) p.Kpos.le))
    have hk := p.Kpos.ne'
    apply le_of_eq
    have hpk : p.k ≠ 0 := by intro h; simp [h] at hk
    field_simp [hpk] <;> ring
  rw [div_eq_mul_inv _ (p.k^2)] at h1 h2 he
  linarith only [mul_le_mul_of_nonneg_left h1 ht.le,h2,he,hb]

theorem value_at_zero (p : Parameters) (D : Statistic) : tilted p D 0 = p.optimum := by
  obtain ⟨s,_,ha,ho⟩ := p.optimum_attained
  refine IsLeast.csInf_eq ?_
  constructor
  · exact ⟨p.T s,p.d s,ha,by rw [ho,zero_mul,add_zero]⟩
  · rintro _ ⟨T,h,hT,rfl⟩
    rw [zero_mul,add_zero]
    exact cost_lower p.Kpos hT

theorem right_quotient (hd : controlled p D c) (hs : stable p D)
    (hm : IsLeast (scores p D) m) :
    Tendsto (fun t => (tilted p D t-p.optimum)/t) (𝓝[>] 0) (𝓝 m) := by
  have hr : 0 < radius p := lt_min zero_lt_one (by have := p.Kpos; positivity)
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ radius p :=
    (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).eventually_le_const hr
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hn (t : ℝ) : (values p D t).Nonempty := by
    obtain ⟨s,_,ha,_⟩ := p.optimum_attained
    exact ⟨_,p.T s,p.d s,ha,rfl⟩
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨r,har,hrm⟩ := exists_between ha
    obtain ⟨δ,hδ,hgap⟩ := score_margin hs hm hrm
    have he : ∀ᶠ t in 𝓝[>] (0:ℝ), t*(r+c+2*p.optimum/p.k^2) ≤ δ/2 := by
      have h1 : Tendsto (fun t : ℝ => t*(r+c+2*p.optimum/p.k^2)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_mul] using
          (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const
            (r+c+2*p.optimum/p.k^2)
      exact h1.eventually_le_const (by positivity)
    filter_upwards [ht,hu,he] with t ht' hu' he'
    refine har.trans_le ((le_div_iff₀ ht').mpr ?_)
    rw [le_sub_iff_add_le,mul_comm,add_comm]
    refine le_csInf (hn t) ?_
    rintro _ ⟨T,h,hT,rfl⟩
    rcases lt_or_ge (p.cost T h) (p.optimum+δ) with hlow|hhigh
    · exact add_le_add (cost_lower p.Kpos hT)
        (mul_le_mul_of_nonneg_left (hgap _ _ hT hlow).le ht'.le)
    exact score_bound hd ht' hu' hT he' hhigh
  · intro a ha
    obtain ⟨T,h,hT,hopt,rfl⟩ := hm.1
    filter_upwards [ht,hu] with t ht' hu'
    apply lt_of_le_of_lt _ ha
    have h1 := tilt_test hd (by rwa [abs_of_pos ht'] : |t| ≤ radius p) hT
    rw [hopt] at h1
    exact (div_le_iff₀ ht').mpr (by linarith)

end Wits.Gaussian.V11

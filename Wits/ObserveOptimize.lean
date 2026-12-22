/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveSum

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

variable {p : Parameters} {S T h d : ℝ → ℝ}

def price (p : Parameters) := 4+2*coeff p+4*scale p
def maximum (p : Parameters) := 1+cap (budget p)*(6+4*(budget p)^2)
def factor (p : Parameters) := 4*price p^2*(maximum p+1)*cap (budget p)

theorem positive (p : Parameters) : 0 < price p ∧ 0 < maximum p ∧ 0 < factor p := by
  have hp : 0 < price p := by unfold price;linarith [coeff_pos p,scale_nn p]
  have hc : 0 < cap (budget p) := by linarith [cap_one (budget p)]
  have hm : 0 < maximum p := by unfold maximum;positivity
  exact ⟨hp,hm,by unfold factor;positivity⟩

theorem optimize {M C b e : ℝ} (hc : 0 < C) (hb : 0 < b)
    (hm : 0 ≤ M) (he : 0 ≤ e) (hl : e ≤ b)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → t*M ≤ C*(e+t^2)) :
    M^2 ≤ 4*C^2*(b+1)*e := by
  rcases hm.eq_or_lt with hz|hz
  · rw [←hz];simp;positivity
  have hu : M ≤ C*(b+1) := by
    linarith [h 1 one_pos le_rfl,mul_le_mul_of_nonneg_left hl hc.le]
  let t := M/(2*C*(b+1))
  have ht : 0 < t := by unfold t;positivity
  have ht' : t ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h1 : 2*C*(b+1)*t = M := mul_div_cancel₀ _ (by positivity)
  have h2 : t*M/2 ≤ C*e := by
    linarith only [h t ht ht',congrArg (fun r => t*r) h1,
       mul_nonneg (mul_pos hc hb).le (sq_nonneg t)]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4*C*(b+1))
  linarith only [h3,congrArg (fun r => M*r) h1]

theorem D_range (ha : Admissible p.source S d) (ht : T ∈ p.canonical)
    (he : delta p S d ≤ 1) :
    0 ≤ D p S d T ∧ D p S d T ≤ maximum p ∧
    D p S d T ≤ cap (budget p)*(delta p S d + gap p S T) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (p.source.map S) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  have hn : 0 ≤ gap p S T := dist_nn _ _
  have h0 : delta p T (p.fit T) ≤ 1 := by rw [delta,ht.2.1];linarith
  have h1 : gap p S T ≤ 6+4*(budget p)^2 :=
    (mass_sum (prior_budget ha he) (prior_budget ht.1 h0)).2
  have hc := cap_one (budget p)
  have h2 := delta_nn ha
  unfold D maximum
  exact ⟨add_nonneg h2 (mul_nonneg (by linarith) hn),
    add_le_add he (mul_le_mul_of_nonneg_left h1 (by linarith)),
    by linarith [le_mul_of_one_le_left h2 hc]⟩

theorem total_price (ha : Admissible p.source S d) (ht : T ∈ p.canonical)
    (he : delta p S d ≤ 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t*p.mse S d T (p.fit T) ≤ price p*(D p S d T+t^2) := by
  have h1 := mul_le_mul_of_nonneg_left (receiver_change ha ht he) ht0.le
  have h2 := fixed_price (admissible_obs ha ht.1) ht ht0 ht1
  have h3 := mul_le_mul_of_nonneg_left (fixed_excess ha ht he) (coeff_pos p).le
  have h4 := (D_range ha ht he).1
  unfold price
  linarith only [h1,h2,h3,mul_le_of_le_one_left h4 ht1,
    mul_nonneg (scale_nn p) h4,sq_nonneg t,mul_nonneg (coeff_pos p).le (sq_nonneg t)]

end Wits.Gaussian.Observe

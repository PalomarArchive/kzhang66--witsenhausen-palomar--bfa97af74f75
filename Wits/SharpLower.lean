/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpSup

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}
open Central
variable {i : Bool} {c : jumps T} {C : Finset (jumps T)} {r e b : ℝ}

def rate (p : Parameters) (T : ℝ → ℝ) (i : Bool) :=
  2/p.k^2 * ∑' c : jumps T, priceQ p T i c
def sharpRate (p : Parameters) (T : ℝ → ℝ) := max (rate p T false) (rate p T true)

theorem finite_lower_ratio (ht : T ∈ p.canonical)
    (h : b < 2/p.k^2*subtotal p T i C) :
    ∀ᶠ e in 𝓝[>] 0, b < ratio p T e := by
  rcases lt_or_ge b 0 with hb|hb
  · filter_upwards [eventually_mem_nhdsWithin] with e he
    exact hb.trans_le (div_nonneg (by positivity) (show 0 < e from he).le)
  filter_upwards [match_budget ht hb h,eventually_mem_nhdsWithin,
    (nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one) : Iio 1 ∈ 𝓝[>] (0:ℝ))]
    with e he he0 he1
  obtain ⟨S,ha,ho,hd,hh⟩ := he
  have hm : p.act S (p.fit T) T (p.fit T) ≤ M p T e :=
    le_csSup (comp_bdd ht (show e < 1 from he1).le) ⟨_,_,ha,ho,hd,rfl⟩
  have h1 := (part_le p i S (p.fit T) T (p.fit T)).trans
    (pow_le_pow_left₀ (le_max_of_le_left (Real.sqrt_nonneg _)) hm 2)
  rw [ratio,lt_div_iff₀ (show 0 < e from he0),show (4:ℕ) = 2*2 by decide,pow_mul]
  exact hh.trans_le (pow_le_pow_left₀ (part_min ..) h1 2)

theorem finite_cap (ht : T ∈ p.canonical) (i : Bool) (C : Finset (jumps T)) :
    2/p.k^2*subtotal p T i C ≤ factor p := by
  by_contra! h
  obtain ⟨_,h1,h2⟩ := ((finite_lower_ratio ht h).and (ratio_cap ht)).exists
  exact (not_le.mpr h1) h2

theorem jumps_summable (ht : T ∈ p.canonical) (i : Bool) : Summable (priceQ p T i) := by
  have h : 0 < 2/p.k^2 := div_pos (by norm_num) p.Kpos
  apply summable_of_sum_le (c := factor p / (2/p.k^2)) (fun c => price_nn p i c)
  intro C
  rw [le_div_iff₀ h,mul_comm]
  exact finite_cap ht i C

theorem rate_subtotals (ht : T ∈ p.canonical) (i : Bool) :
    Tendsto (fun C => 2/p.k^2*subtotal p T i C) atTop (𝓝 (rate p T i)) :=
  ((jumps_summable ht i).hasSum : Tendsto (subtotal p T i) atTop _).const_mul _

theorem part_lower_limit (ht : T ∈ p.canonical) (hb : b < rate p T i) :
    ∀ᶠ e in 𝓝[>] 0, b < ratio p T e := by
  obtain ⟨C,hc⟩ := ((rate_subtotals ht i).eventually_const_lt hb).exists
  exact finite_lower_ratio ht hc

theorem sharp_lower (ht : T ∈ p.canonical) (hb : b < sharpRate p T) :
    ∀ᶠ e in 𝓝[>] 0, b < ratio p T e := by
  rcases lt_max_iff.mp hb with h|h <;> exact part_lower_limit ht h

theorem jump_power (ht : T ∈ p.canonical) (c : jumps T) :
    ∀ᶠ e in 𝓝[>] 0, Central.dens p c.1*(width c)^3/p.k^2 < ratio p T e := by
  apply finite_lower_ratio (C := {c}) (i := false) ht
  have hd : 0 < Central.dens p c.1 := gaussianPDFReal_pos _ _ _ p.Vpos
  have hw := width_pos c
  have hk := p.Kpos
  simp only [subtotal,Finset.sum_singleton,priceQ,amp2,dist_first,← show width c =
    T c.1-leftSignal T c.1 from rfl]
  rw [div_mul_div_comm,div_lt_div_iff₀ hk (mul_pos hk hw)]
  nlinarith [show 0 < dens p c.val*width c^4*p.k^2 from by positivity]

end Wits.Gaussian.Sharp

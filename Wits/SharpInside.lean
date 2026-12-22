/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpOutside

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
variable {η t : ℝ} {N : ℕ}

theorem inside (ht : T ∈ p.canonical) (hb : 0 < b) (hb' : b ≤ 2*p.k^2)
    (he : 0 < η) (hc : ∀ c : jumps T, |c.1| ≤ N → c ∈ C) (i : Bool)
    (hf : ∀ c ∈ C, 0 < fallQ p c η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ S, Admissible p.source S (p.fit T) → p.obs S = p.obs T →
      (∫ x in zone N, debit p T i t x (S x)) ≤
      (b*windowQ p N+areas p T i C η)*t^2 := by
  filter_upwards [debit_bound ht i hb hb' he hc,eventually_mem_nhdsWithin,small_time 1]
    with t hh h0 h1
  have ht0 : 0 < t := h0
  have ht1 : t ≤ 1 := by simpa using h1
  intro S ha hs
  have hm : MeasurableSet (zone N) := measurableSet_lt (continuous_id.abs.measurable) measurable_const
  have hr : ∀ᵐ x : ℝ, S x ∈ closure (range T) :=
    ae_iff.mpr (gaussianReal_absolutelyContinuous' 0 p.Vpos (ae_iff.mp (range_mem ha ht hs)))
  obtain ⟨hi,hn,hl⟩ := window_pay ht N ht0 ht1 hb
  obtain ⟨hi',hl'⟩ := hats_area i he ht0 hf
  apply le_trans (integral_mono_ae (debit_total ha ht i t).1.restrict (hi.add hi').restrict ?_)
  · apply le_trans (setIntegral_le_integral (hi.add hi') (.of_forall fun x =>
      add_nonneg (hn x) (hats_nn ..)))
    simp only [Pi.add_apply]
    rw [integral_add hi hi',hl',add_mul]
    exact add_le_add_left hl _
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hr] with x hx hx'
  exact hh x (S x) (show |x| < (N:ℝ) from hx).le hx'

theorem price_all (ht : T ∈ p.canonical) (i : Bool) (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ S, Admissible p.source S (p.fit T) → p.obs S = p.obs T →
      t*actionPart p i S (p.fit T) T (p.fit T) ≤
        delta p S (p.fit T)+(rate p T i/4+b)*t^2 := by
  have hk := p.Kpos
  have he : 0 < b/3 := by positivity
  obtain ⟨N,hN⟩ := ((tail_zero p).eventually_lt_const he).exists
  obtain ⟨C,hC⟩ := compact_jumps ht N
  obtain ⟨η,hη,hF,hA⟩ := choose_hats ht i C he
  have hw : ∀ᶠ a in 𝓝[>] (0:ℝ), a*windowQ p N < b/3 :=
    ((tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).mul_const
      (windowQ p N)).eventually_lt_const (by simpa using he)
  obtain ⟨a,ha,hk',ha'⟩ := (eventually_mem_nhdsWithin.and ((show ∀ᶠ a in 𝓝[>] (0:ℝ),
    a < 2*p.k^2 from nhdsWithin_le_nhds (gt_mem_nhds (by positivity))).and hw)).exists
  filter_upwards [inside ht ha hk'.le hη hC i hF,small_time (Observe.coeff p),
    eventually_mem_nhdsWithin] with t hh h1 h0
  intro S haS hs
  have h1' := outside haS ht i N h0 h1
  have h2' := hh S haS hs
  have h3 : a*windowQ p N+areas p T i C η+tailQ p N ≤ rate p T i/4+b := by linarith
  linarith only [h1',h2',mul_le_mul_of_nonneg_right h3 (sq_nonneg t)]

end Wits.Gaussian.Sharp

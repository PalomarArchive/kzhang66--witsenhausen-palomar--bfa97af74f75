/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpCompact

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

def debit (p : Parameters) (T : ℝ → ℝ) (i : Bool) (t x u : ℝ) :=
  dens p x*(t*dist2 i (p.fit T) u (T x)-toll p T x u)

theorem small_time (a : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), t*a ≤ 1 := by
  have he : Tendsto (fun t : ℝ => t*a) (𝓝[>] 0) (𝓝 (0*a)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
  exact (he.eventually_lt_const (by simp : 0*a < 1)).mono fun _ h => h.le

theorem debit_bound (ht : T ∈ p.canonical) (i : Bool) (hb : 0 < b) (hb' : b ≤ 2*p.k^2)
    (he : 0 < η) (hc : ∀ c : jumps T, |c.1| ≤ N → c ∈ C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x u : ℝ, |x| ≤ N → u ∈ closure (range T) →
      debit p T i t x u ≤ dens p x*(b*t*Parameters.window T N t x)+hats p T i C η t x := by
  let m := bounds p N
  have hd : 0 < b/(25+128*m^4) := by positivity
  filter_upwards [compact_locate ht hd he hc i,small_time (outer p),
    eventually_mem_nhdsWithin] with t hl htime ht0
  intro x u hx hu
  have ht' : 0 < t := ht0
  have hd0 : 0 ≤ dens p x := gaussianPDFReal_nonneg ..
  have hn : 0 ≤ dens p x*(b*t*Parameters.window T N t x) :=
    mul_nonneg hd0 (mul_nonneg (by positivity) (Parameters.window_nn (target ht).inc.monotone ht'.le _ _))
  have hn' := hats_nn p T i C η t x
  have hu' : H p*(1+|x|) ≤ m :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [H_min p])
  have hv := (Observe.linear ht x).trans hu'
  by_cases h : m < |u|
  · apply le_trans _ (add_nonneg hn hn')
    apply mul_nonpos_of_nonneg_of_nonpos hd0
    apply sub_nonpos.mpr
    apply le_trans (mul_le_mul_of_nonneg_left ((dist_le_bill ht i u _).trans
      (far_bill ht (hu'.trans_lt h))) ht'.le)
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (toll_nn ht _ _) htime
  rcases hl x u hx (le_of_not_gt h) hv hu with h0|h0|h0|⟨c,hc',ho,h1,h2⟩
  · exact False.elim (h0 (endpoint_zero ht x).2)
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (small_debit ht i ht' hb hb' hx (le_of_not_gt h) hv h0) hd0) hn'
  · apply le_trans _ (add_nonneg hn hn')
    change t*(dens p x*dist2 i (p.fit T) u (T x)) < dens p x*toll p T x u at h0
    unfold debit
    linarith
  exact le_add_of_nonneg_of_le hn (cross_hat ht ht' hu hc' ho h1 h2)

theorem debit_total (ha : Admissible p.source S (p.fit T)) (ht : T ∈ p.canonical)
    (i : Bool) (t : ℝ) :
    Integrable (fun x => debit p T i t x (S x)) ∧
    (∫ x, debit p T i t x (S x)) =
    t*actionPart p i S (p.fit T) T (p.fit T)-delta p S (p.fit T) := by
  obtain ⟨h1,h2⟩ := part_pair ha ht.1 i
  obtain ⟨h3,h4⟩ := toll_total ha ht
  obtain ⟨h5,h6⟩ := to_density ((h1.const_mul t).sub h3)
  refine ⟨h5,h6.trans ?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub (h1.const_mul t) h3,integral_const_mul,h2,h4]

end Wits.Gaussian.Sharp

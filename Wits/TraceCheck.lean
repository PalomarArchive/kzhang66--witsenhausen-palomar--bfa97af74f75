/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ActionMetric
public import Wits.TraceDomain

@[expose] public section
/- v8 L212-218, L2386-2408 and L2499-2505. Restrict both assertions to
   canonical right-continuous, optimal pairs at the classical parameters.
   A single positive jump suffices to contradict the unrestricted quantifier. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Trace
open Search Reference
set_option maxHeartbeats 1100000

def leftSignal (T : ℝ → ℝ) (c : ℝ) := sSup (T '' Iio c)
def pair (p : Parameters) (T : ℝ → ℝ) :=
  Admissible p.source T (p.fit T) ∧ p.cost T (p.fit T) = p.optimum ∧
  (∀ x, Tendsto T (𝓝[>] x) (𝓝 (T x))) ∧
  ∀ x, Last (p.k^2) (R (p.fit T)) x (T x)

theorem pair_exists (p : Parameters) : ∃ T, pair p T := by
  obtain ⟨r,_,ha,ho⟩ := p.optimum_attained
  refine ⟨p.T r,?_⟩
  have he : p.fit (p.T r) = p.d r := (p.optimal_receiver ho).symm
  unfold pair
  rw [he]
  exact ⟨ha,ho,right_continuous p.Kpos (p.decoded_smooth r).1.continuous
    (p.signal_last r),p.signal_last r⟩

def test (p : Parameters) (T : ℝ → ℝ) (r g z₀ p₀ : ℝ) :=
    g*p₀ ≤ U p.source (Iic r) T (T r) z₀ →
    lower g p₀ z₀ ≤ R (p.fit T) (T r)
theorem trial_exact (p : Parameters) {T : ℝ → ℝ} (ha : pair p T)
    {r g : ℝ} (hg : 0 < g) (hl : g ≤ T r - leftSignal T r) :
    (∃ p₀ : ℝ, p₀ < -1 ∧ ¬ test p T r g (-1) p₀) ∧
    (∀ z₀ p₀ : ℝ, -5 ≤ z₀ → z₀ < 0 → 0 ≤ p₀ → test p T r g z₀ p₀) := by
  have hmono : StrictMono T := (p.lemma_2_2 ha.1 ha.2.1 ha.2.2.1).2.2.2.1
  have hpre : ∀ x < r, T x ≤ T r-g := by
    intro x hx
    have hsub : BddAbove (T '' Iio r) := ⟨T r,by rintro _ ⟨y,hy,rfl⟩; exact (hmono hy).le⟩
    have he : T x ≤ leftSignal T r := le_csSup hsub (mem_image_of_mem T hx)
    linarith
  obtain ⟨p₀,hp,hb,hr⟩ := trace_failure p ha.1.sig hg hpre
  obtain ⟨_,hq⟩ := lemma_S4_5 p ha.1.sig (signal_moment p.source_moment.1 ha.1).1 hg hpre
    (fun _ hx => (hmono hx).le)
  exact ⟨⟨p₀,hp,fun h => not_le_of_gt hr (h hb)⟩,hq⟩

/-- Only the first jump asserted in 3.1 at one parameter pair. -/
def centralClaim := ∀ T, pair classical T → ∃ r ∈ Ioo (-5.4:ℝ) 5.4, 1 < T r-leftSignal T r
/-- Only the subcase u=T(r), g=1, z₀=-1 of the unsigned conclusion. -/
def unrestrictedClaim := ∀ T, pair classical T →
  ∀ r ∈ Ioo (-5.4:ℝ) 5.4, 1 < T r-leftSignal T r → ∀ p₀, test classical T r 1 (-1) p₀
theorem incompatible_v8 : ¬ (centralClaim ∧ unrestrictedClaim) := by
  rintro ⟨hc,ht⟩
  obtain ⟨T,hT⟩ := pair_exists classical
  obtain ⟨r,hr,hg⟩ := hc T hT
  obtain ⟨p₀,_,hn⟩ := (trial_exact classical hT zero_lt_one hg.le).1
  exact hn (ht T hT r hr hg p₀)

/-- The nonnegative version suffices for all positive trial weights,
    including every exact exponential trial used in the description. -/
theorem positive_trials (p : Parameters) {T : ℝ → ℝ} (ha : pair p T)
    {r g z₀ : ℝ} (hg : 0 < g) (hl : g ≤ T r - leftSignal T r)
    (hlz : -5 ≤ z₀) (hz : z₀ < 0) (j : ℤ) :
    test p T r g z₀ (Real.exp (0.025*j)) :=
  (trial_exact p ha hg hl).2 z₀ _ hlz hz (Real.exp_pos _).le
end Wits.Gaussian.Trace

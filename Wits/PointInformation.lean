/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PointBrackets

@[expose] public section
/- Corollary 4.6, qualitative statement. The same retained families
   are used for both actions. No running time bound is implicit here. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters
open Intervals Search
set_option maxHeartbeats 800000
variable (p : Parameters)

def Stops (l u : ℕ → ℚ) (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (l i:ℝ) ≤ v ∧ v ≤ (u i:ℝ) ∧ (u i:ℝ)-l i < ε

theorem signal_agree {x v : ℝ} (h : ∀ T ∈ p.canonical, ContinuousAt T x ∧ T x = v) :
    p.optVals x = {v} := by
  ext a
  constructor
  · rintro ⟨r,hr,ha⟩
    obtain ⟨hc,he⟩ := h _ (p.in_canonical hr).1
    exact (p.unique_at_continuity hc a ha).trans he
  intro ht
  obtain ⟨r,hr,_⟩ := p.optimum_attained
  rw [mem_singleton_iff] at ht
  rw [ht,← (h _ (p.in_canonical hr).1).2]
  exact ⟨r,hr,(p.signal_last r x).1⟩

theorem receiver_agree {y v : ℝ} (h : ∀ T ∈ p.canonical, p.fit T y = v) :
    p.recVals y = {v} := by
  rw [p.receiver_endpoints]
  ext a
  constructor
  · rintro ⟨T,hT,rfl⟩
    exact h T hT
  intro ht
  obtain ⟨r,hr,_⟩ := p.optimum_attained
  exact ⟨_,(p.in_canonical hr).1,(h _ (p.in_canonical hr).1).trans (mem_singleton_iff.mp ht).symm⟩

theorem ProbeData.intervals {p : Parameters} (w : p.ProbeData) (x y : ℝ) :
    ∃ (b : w.Probes x y) (a c d e : ℕ → ℚ),
      (∀ i, (b.survivors i).Finite ∧ (b.survivors i).Nonempty) ∧
      Bracket (p.optVals x) b.survivors (b.S b.l) (b.S b.u) pad a c ∧
      Bracket (p.recVals y) b.survivors b.H b.H pad d e ∧
      Tendsto (fun i => (lower a i:ℝ)) atTop
        (𝓝 (sInf ((fun T => sSup (T '' Iio x)) '' p.canonical))) ∧
      Tendsto (fun i => (upper c i:ℝ)) atTop (𝓝 (sSup ((fun T => T x) '' p.canonical))) ∧
      Nested ((fun T => p.fit T y) '' p.canonical) (lower d) (upper e) ∧
      (∀ v : ℝ, (∀ T ∈ p.canonical, ContinuousAt T x ∧ T x = v) →
        Stops (lower a) (upper c) v) ∧
      (∀ v : ℝ, (∀ T ∈ p.canonical, p.fit T y = v) → Stops (lower d) (upper e) v) := by
  obtain ⟨b⟩ := w.probes x y
  obtain ⟨a,c,d,e,hs,hh⟩ := b.interval_pair
  refine ⟨b,a,c,d,e,fun i => ⟨retained_finite _ _,w.retained_ne _⟩,hs,hh,?_,?_,?_,?_,?_⟩
  · rw [← p.left_endpoint]
    exact hs.limits.2.2.2.1
  · rw [← p.right_endpoint]
    exact hs.limits.2.2.2.2
  · rw [← p.receiver_endpoints]
    exact hh.limits
  · intro v hv
    apply width_zero hs.limits <;> simp [p.signal_agree hv]
  intro v hv
  apply width_zero hh.limits <;> simp [p.receiver_agree hv]

theorem corollary_4_6_intervals (ha : p.enumerates) (x y : ℝ) :
    ∃ a c d e : ℕ → ℚ,
      Monotone a ∧ Antitone c ∧
      (∀ i, (a i:ℝ) ≤ sInf (p.optVals x) ∧ sInf (p.optVals x) ≤ sSup (p.optVals x) ∧
        sSup (p.optVals x) ≤ (c i:ℝ)) ∧
      Tendsto (fun i => (a i:ℝ)) atTop
        (𝓝 (sInf ((fun T => sSup (T '' Iio x)) '' p.canonical))) ∧
      Tendsto (fun i => (c i:ℝ)) atTop (𝓝 (sSup ((fun T => T x) '' p.canonical))) ∧
      Nested ((fun T => p.fit T y) '' p.canonical) d e ∧
      (∀ v : ℝ, (∀ T ∈ p.canonical, ContinuousAt T x ∧ T x = v) → Stops a c v) ∧
      (∀ v : ℝ, (∀ T ∈ p.canonical, p.fit T y = v) → Stops d e v) := by
  obtain ⟨w⟩ := p.lemma_4_3_tables ha
  obtain ⟨_,a,c,d,e,_,hs,_,ht⟩ := w.probeData.intervals x y
  exact ⟨lower a,upper c,lower d,upper e,hs.limits.1,hs.limits.2.1,hs.limits.2.2.1,ht⟩
end Wits.Gaussian.Parameters

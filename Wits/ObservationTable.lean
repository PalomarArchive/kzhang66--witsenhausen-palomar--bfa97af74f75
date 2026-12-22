/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ReceiverCost

@[expose] public section
/- Appendix C, observation stage under the two indicated cutoff tests
   of Eq. (C.1). No assumption on a tabulated receiver is left. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.Cutoff
open Search Grid
set_option maxHeartbeats 850000

structure Observation (σ : ℝ) (m N : ℕ) (τ : ℝ) (r : Bits) (d : ℝ → ℝ) : Prop where
  rational : RationalStep d
  outside : ∀ y : ℝ, (m:ℝ) < |y| → d y = 0
  growth : ∀ y : ℝ, |d y| ≤ 2*|y|+2*(σ+1)+1
  uniform : ∀ y : ℝ, |y| ≤ m → |d y-trial σ (profile r) y| ≤ 2*precision m (σ+1) τ
  cost : ∀ K x v : ℝ, |v| ≤ (m:ℝ)/2 →
    |row K (R d) x v-row K (R (trial σ (profile r))) x v| ≤ 2*τ

theorem observation_table {m N : ℕ} (hm : 0 < m) (hN : 100*m^2 ≤ N)
    {σ τ : ℝ} (hs : 0 < σ) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hc : radius σ m N ≤ precision m (σ+1) τ)
    (he : (∫ z, tail m (σ+1) z ∂noise) ≤ τ) :
    ∃ (n b : ℕ), m ≤ n ∧ meshL σ m N * mesh n ≤ precision m (σ+1) τ ∧
      mesh b ≤ precision m (σ+1) τ / 2 ∧
      ∀ r s, rank r (2*N^2) = rank s (2*N^2) →
        Observation σ m N τ r (receiver σ N m n b s) := by
  have hξ : 0 < precision m (σ+1) τ := by unfold precision;positivity
  have hu : 2*precision m (σ+1) τ ≤ 1 := by
    unfold precision
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg (α := ℝ) m)]
  obtain ⟨n,b,hn,h1,h2⟩ := mesh_exists m N σ hξ
  refine ⟨n,b,hn,h1,h2,?_⟩
  intro r s hrs
  rw [← receiver_prefix (σ := σ) hrs]
  have hM : RationalStep (receiver σ N m n b r) := tab_finite hn _
  have ho (y : ℝ) (hy : (m:ℝ) < |y|) : receiver σ N m n b r y = 0 := by
    simp [receiver,table,not_le.mpr hy]
  have hd (y : ℝ) (hy : |y| ≤ m) := table_uniform hs hm hN hc h1 h2 r hy
  have hg (y : ℝ) : |receiver σ N m n b r y| ≤ 2*|y|+2*(σ+1)+1 := by
    rcases le_or_gt |y| m with h|h
    · linarith only [hu,trial_bound hs (profile r) y,
        (abs_sub_abs_le_abs_sub _ _).trans (hd y h)]
    rw [ho y h,abs_zero]
    positivity
  refine ⟨hM,ho,hg,hd,?_⟩
  intro K x v hv
  apply gaussian_C2 (Nat.cast_nonneg _) (by positivity : 0 ≤ σ+1) ht.le hv
    hM.meas (trial_cont _ _).measurable hg _ hd he K x
  exact fun y => (trial_bound hs (profile r) y).trans (le_add_of_nonneg_right zero_le_one)
end Wits.Gaussian.Cutoff

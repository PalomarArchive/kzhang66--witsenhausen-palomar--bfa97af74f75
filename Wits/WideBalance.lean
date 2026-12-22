/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideVariation

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}

theorem two_charges {C : Finset ℝ} (f g : ℝ → Prop) [DecidablePred f] [DecidablePred g]
    {u v : ℝ} (hp : 0 < x)
    (hh : ∀ r ∈ C, (if f r then u*a else 0) + (if g r then v*a else 0) ≤ height T r) :
    u*((C.filter f).card*(a/x)) + v*((C.filter g).card*(a/x)) ≤ (∑ r ∈ C, height T r)/x := by
  have ht := Finset.sum_le_sum hh
  rw [Finset.sum_add_distrib,← Finset.sum_filter f (fun _ => u*a),
      ← Finset.sum_filter g (fun _ => v*a),Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at ht
  apply le_trans _ (div_le_div_of_nonneg_right ht hp.le)
  exact le_of_eq (by ring)

theorem freq_balance (ht : T ∈ p.canonical) (a γ b M : ℝ) :
    (b-γ)*frequency p T a M b + γ*frequency p T a M γ ≤ variation p T M := by
  apply two_charges _ _ p.hs
  intro r hr
  have hp := ((point_iff ht _ r).mp hr).2
  split_ifs with h h' h' <;> linarith

theorem bad_balance (ht : T ∈ p.canonical) (ha : 0 < a) (hb : 0 < b)
    (hlo : 4-η ≤ b) (hhi : b < 4) (M γ : ℝ) :
    b*frequency p T a M b + min γ η * shareBad p T a M γ η ≤ variation p T M := by
  unfold shareBad unusual marks
  rw [Finset.filter_filter]
  apply two_charges _ _ p.hs
  intro r hr
  have hp := ((point_iff ht _ r).mp hr).2
  have hm := mul_le_mul_of_nonneg_right (min_le_left γ η) ha.le
  have hn := mul_le_mul_of_nonneg_right (min_le_right γ η) ha.le
  have hd := mul_le_mul_of_nonneg_right hlo ha.le
  have hu := mul_lt_mul_of_pos_right hhi ha
  have := mul_pos hb ha
  split_ifs with h h' h'
  · rcases h' with ⟨_,h'|h'⟩ <;>linarith
  · linarith
  · linarith [h'.1]
  · linarith
end Wits.Gaussian.Wide

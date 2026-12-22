/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteUpper
public import Wits.V13FiniteSlack

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

def B (p : Parameters) (T : ℝ → ℝ) := ∫ x, R (p.fit T) (T x) ∂p.source

theorem bills (ha : Admissible p.source T (p.fit T)) :
    p.cost T (p.fit T) = p.k^2*(∫ x, (T x-x)^2 ∂p.source) + B p T := by
  unfold cost J B
  rw [integral_prod _ ha.est]
  rfl

theorem integrated (ha : Admissible p.source T (p.fit T))
    (hl : 0 < ℓ) (hd : 2*ℓ < d) (hs : 2*p.k^2*A < ℓ^2*TableBound.Q (d/2))
    (hc : 0 ≤ c) (hcap : c ≤ A/2) :
    ∃ S : Set ℝ, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → d < |u-v|) ∧
      (∫ x, W S c x ∂p.source)/C (p.k^2) ℓ + B p T/(2*p.k^2) ≤ p.cost T (p.fit T)/p.k^2 := by
  let S := reps (p.fit T) (level (p.fit T) (p.k^2) A) ℓ
  have H := at_level ha hl hd hs
  refine ⟨S,fun _ hu _ hv hne => reps_apart H hu hv hne,?_⟩
  have hh : Integrable (fun x => R (p.fit T) (T x)) p.source := ha.est.integral_prod_left
  have hk := p.Kpos
  have hC : 0 < C (p.k^2) ℓ := lt_of_lt_of_le zero_lt_one (fee_one hk hl)
  have hi := hh.div_const (2*p.k^2)
  have hm : (∫ x, W S c x ∂p.source) ≤
      ∫ x, C (p.k^2) ℓ*((T x-x)^2+R (p.fit T) (T x)/(2*p.k^2)) ∂p.source := by
    apply integral_mono (cap_int S hc) ((ha.effort.add hi).const_mul _)
    intro x
    simp only [Pi.add_apply]
    rw [sub_sq_comm (T x) x]
    exact slack H hcap (u := T x) (fun h => h) x
  rw [integral_const_mul,integral_add ha.effort hi,integral_div] at hm
  have ht := (div_le_iff₀ hC).mpr (hm.trans_eq (mul_comm _ _))
  rw [bills ha]
  unfold B
  apply (add_le_add ht (le_refl (B p T/(2*p.k^2)))).trans
  unfold B
  have := p.hk
  apply le_of_eq
  field_simp
  ring

def Packing (p : Parameters) (d c : ℝ) :=
  ∀ S : Set ℝ, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → d ≤ |u-v|) →
    (∫ x, W (grid d) c x ∂p.source) ≤ ∫ x, W S c x ∂p.source

theorem finite_comparison (ha : Admissible p.source T (p.fit T))
    (ho : p.cost T (p.fit T) = p.optimum) (hl : 0 < ℓ) (hd : 2*ℓ < d)
    (hA : 0 < A) (hs : 2*p.k^2*A < ℓ^2*TableBound.Q (d/2)) (hw : 0 < w)
    (hc : c = min (A/2) (d^2/4)) (hp : Packing p d c) :
    (∫ x, W (grid d) c x ∂p.source)/C (p.k^2) ℓ + B p T/(2*p.k^2) ≤ p.optimum/p.k^2 ∧
    p.optimum/p.k^2 ≤ min (p.σ^2) (M p w + 8*((w/2)*bell (w/2)+TableBound.Q (w/2))/p.k^2) := by
  obtain ⟨S,hsep,hb⟩ := integrated ha hl hd hs (show 0 ≤ c by rw [hc]; positivity)
    (show c ≤ A/2 by rw [hc];exact min_le_left _ _)
  rw [ho] at hb
  have hg : 0 < C (p.k^2) ℓ := lt_of_lt_of_le zero_lt_one (fee_one p.Kpos hl)
  refine ⟨?_,finite_upper p hw⟩
  have hv := hp S (fun u hu v hv hne => (hsep u hu v hv hne).le)
  exact (add_le_add (div_le_div_of_nonneg_right hv hg.le) le_rfl).trans hb
end Wits.Gaussian.V13.Fin

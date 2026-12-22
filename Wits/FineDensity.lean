/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineSplitLimit
public import Wits.FineFixed

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {U H : ℕ → ℝ → ℝ} {L : ℕ → ℕ} {V : ℝ → ℝ}
variable {I : Set ℝ} {c M q : ℝ}

theorem share_at_limit (ht : T ∈ p.canonical) (hl : Tendsto L atTop atTop)
    (hu : ∀ n, Admissible p.source (U n) (p.fit T) ∧ levels (L n) (U n) ∧ Monotone (U n))
    (he : Tendsto (fun n => (L n:ℝ)^2*(p.cost (U n) (p.fit T)-p.optimum)) atTop (𝓝 (A p T)))
    (hq : Tendsto (fun n => share (L n) (U n) (Ioc a b)) atTop (𝓝 q)) :
    q = bill p T a b/total p T := by
  apply contact (M := total p T) (mass_positive ht)
  intro c hc
  let I := Ioc a b
  have hi : MeasurableSet I := measurableSet_Ioc
  have h2 : total p T - bill p T a b = ∫ x in Iᶜ, mass p T x := by
    unfold total bill
    exact sub_eq_of_eq_add' (integral_add_compl hi (mass_integrable ht)).symm
  rw [h2]
  have hg := ((used_limit ht hi).const_mul (3*c^2)).add
    ((used_limit ht hi.compl).const_mul (3*(total p T)^2))
  apply le_of_tendsto hg
  refine .of_forall fun j => ?_
  have ha : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hb := ((ha.mul_const (used p T j I)).const_mul (3*c^2)).add
    ((ha.mul_const (used p T j Iᶜ)).const_mul (3*(total p T)^2))
  rw [one_mul,one_mul] at hb
  apply le_of_tendsto hb
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact two_scales ht hl hu he hq hc j hα

theorem density (ht : T ∈ p.canonical) (hl : Tendsto L atTop atTop)
    (hu : ∀ n, Admissible p.source (U n) (p.fit T) ∧ levels (L n) (U n) ∧ Monotone (U n))
    (he : Tendsto (fun n => (L n:ℝ)^2*(p.cost (U n) (p.fit T)-p.optimum)) atTop (𝓝 (A p T))) (a b : ℝ) :
    Tendsto (fun n => share (L n) (U n) (Ioc a b)) atTop (𝓝 (bill p T a b/total p T)) := by
  apply cluster_unique (fun n => share_bound (hu n).2.1 _)
  intro k hk q hq
  exact share_at_limit (L := L ∘ k) (U := U ∘ k) ht (hl.comp hk) (fun n => hu (k n))
    (he.comp hk) hq

theorem design (ht : T ∈ p.canonical) (hl : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n) :
    ∃ U : ℕ → ℝ → ℝ, (∀ n, Admissible p.source (U n) (p.fit T) ∧ levels (L n) (U n) ∧
      Monotone (U n)) ∧
      Tendsto (fun n => (L n:ℝ)^2*(p.cost (U n) (p.fit T)-p.optimum)) atTop (𝓝 (A p T)) ∧
      ∀ a b, Tendsto (fun n => (((U n '' Ioc a b).ncard : ℝ)/(L n:ℝ))) atTop
        (𝓝 ((∫ x in Ioc a b, mass p T x)/(∫ x, mass p T x))) := by
  obtain ⟨U,hu,he⟩ := construct_fixed ht hl hp
  exact ⟨U,hu,he,density ht hl hu he⟩

end Wits.Gaussian.Fine

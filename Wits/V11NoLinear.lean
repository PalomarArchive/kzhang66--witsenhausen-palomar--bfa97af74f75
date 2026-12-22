/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11LatticeTest
public import Wits.V11LinearCost

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

def band (p : Parameters) := p.σ = 5 ∧ 0.1 ≤ p.k ∧ p.k ≤ 0.5

theorem no_linear (ht : T ∈ p.canonical) (hb : band p) (ha : 0 < a)
    (hl : ∀ x, T x = a*x) : False := by
  have h1 : T = fun x => a*x := funext hl
  rw [h1] at ht
  have h2 := linear_formula ha hb.1 ht.1
  rw [ht.2.1] at h2
  exact (not_le.mpr (achievable p hb.2.1 hb.2.2)) ((linear_floor p.Kpos ha).trans_eq h2.symm)

theorem no_affine (ht : T ∈ p.canonical) (hb : band p) (hl : ∀ x, T x = a+b*x) : False := by
  obtain ⟨ha,hb',_⟩ := p.affine_rigidity ht.1 ht.2.1 zero_lt_one
    (a := a) (b := b) (.of_forall fun x _ => hl x)
  exact no_linear ht hb hb' fun x => by rw [hl,ha,zero_add]

theorem no_relation (ht : T ∈ p.canonical) (hb : band p) {P : BiPoly} (hp : P ≠ 0) :
    p.source {x | evaluate P x (T x) = 0} = 0 := by
  by_contra hn
  obtain ⟨u,hu,he⟩ := theorem_S19_1_algebraic ht P hp (pos_iff_ne_zero.mpr hn)
  exact no_linear ht hb hu he

theorem linear_signal_ae (hb : band p) (ha : Admissible p.source T h) (ho : p.cost T h = p.optimum)
    (he : ∀ᵐ x ∂p.source, T x = a+b*x) : False := by
  obtain ⟨r,hr,hs⟩ := p.exact_optimal_rep ha ho
  have hl := p.affine_identity (r := r) (a := a) (b := b) zero_lt_one (by
    filter_upwards [hs.1,he] with x h1 h2
    exact fun _ => h1.symm.trans h2)
  exact no_affine (p.in_canonical hr).1 hb hl

end Wits.Gaussian.V11

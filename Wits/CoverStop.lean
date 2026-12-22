/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CoverRate

@[expose] public section
/- The first passing upper enclosure suffices at every requested
   precision b. The comparison uses rationals. Existence of rational
   enclosures is proved separately from the finite comparison rule. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Cutoff
set_option maxHeartbeats 1500000
theorem coverCoeff_nn (p : Parameters) (m : ℕ) : 0 ≤ p.coverCoeff m := by
  have := p.maxDensity_nn
  have ht := p.tailFactor_nn
  have hk := p.hk
  have hm := p.multiplier_nn (Nat.cast_nonneg m)
  unfold coverCoeff
  positivity

namespace Plan
variable {p : Parameters} (w : p.Plan)
def bound (q : ℕ) : ℝ := p.coverCoeff (w.m q) * Real.sqrt (η q)
def encloses (z : ℕ → ℕ → ℚ) :=
  ∀ b q, w.bound q ≤ (z b q:ℝ) ∧ (z b q:ℝ) ≤ w.bound q+((1/2:ℝ)^b)^2/2

theorem enclosures : ∃ z, w.encloses z := by
  have h (b q : ℕ) : ∃ r : ℚ, w.bound q ≤ (r:ℝ) ∧ (r:ℝ) ≤ w.bound q+((1/2:ℝ)^b)^2/2 := by
    obtain ⟨r,h1,h2⟩ := exists_rat_btwn
      (lt_add_of_pos_right (w.bound q) (by positivity : 0 < ((1/2:ℝ)^b)^2/2))
    exact ⟨r,h1.le,h2.le⟩
  choose z hz using h
  exact ⟨z,hz⟩

theorem root_small (q : ℕ) : Real.sqrt (η q) ≤ 1 :=
  Real.sqrt_le_one.mpr (pow_le_one₀ (by norm_num) (by norm_num))

theorem below_shift (n : ℕ) : w.bound (6*n) ≤ p.coverCoeff (w.m (6*n))*shift n := by
  have h := shift_estimates n
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).mpr ⟨h.1.le,h.2.2⟩)
    (p.coverCoeff_nn _)

def passes (z : ℕ → ℕ → ℚ) (b q : ℕ) :=
  b ≤ q+1 ∧ z b q < ((1/2:ℚ)^b)^2
instance (z : ℕ → ℕ → ℚ) (b q : ℕ) : Decidable (passes z b q) := by
  unfold passes;infer_instance

theorem passes_iff (z : ℕ → ℕ → ℚ) (b q : ℕ) :
    passes z b q ↔ b ≤ q+1 ∧ (z b q:ℝ) < ((1/2:ℝ)^b)^2 := by
  unfold passes
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  rfl

theorem first_bound :
    ∃ C : ℕ, ∀ z, w.encloses z → ∀ b : ℕ, 1 ≤ b →
      ∃ q : ℕ, passes z b q ∧ (∀ j < q, ¬ passes z b j) ∧ q+1 ≤ C*b := by
  obtain ⟨C,hC⟩ := w.cover_stages
  refine ⟨2*C,?_⟩
  intro z hz b hb
  obtain ⟨n,⟨hn,hr⟩,hl⟩ := hC (b+1) (by omega)
  have hp : passes z b (6*n) := by
    refine (passes_iff _ _ _).mpr ⟨by omega,?_⟩
    have h1 := (w.below_shift n).trans_lt hr
    rw [pow_succ _ b] at h1
    linarith only [h1,(hz b (6*n)).2,sq_nonneg ((1/2:ℝ)^b)]
  have he : ∃ q, passes z b q := ⟨_,hp⟩
  refine ⟨Nat.find he,Nat.find_spec he,fun _ hj => Nat.find_min he hj,?_⟩
  nlinarith [Nat.find_min' he hp]
namespace Output
variable {w} (a : w.Output)

theorem action_bound {q : ℕ} {r : Bits} (hr : p.F r = p.optimum) :
    p.mse (via a.e a.S q r) (via a.e a.h q r) (p.T r) (p.d r) ≤ w.bound q := by
  obtain ⟨_,_,he⟩ := a.eval q r
  exact p.cover_estimate (w.cutoff_checks _) he hr (a.approximation.sig _ _)
    (a.approximation.recv _ _) (Real.sqrt_pos.2 (eta_pos _)) (root_small q)
    (Real.sq_sqrt (eta_pos q).le).ge

def covers (b q : ℕ) := ∀ T d, Admissible p.source T d → p.cost T d = p.optimum →
  ∃ v ∈ Machine.survivors q (a.scores q),
    let s := Machine.bits v
    Grid.RationalStep (a.S q s) ∧ Grid.RationalStep (a.h q s) ∧
    Admissible p.source (a.S q s) (a.h q s) ∧
    p.cost (a.S q s) (a.h q s) ≤ p.optimum + 4*η q ∧
    p.act (a.S q s) (a.h q s) T d < (1/2:ℝ)^b

theorem accepted_cover {b q : ℕ} (hb : w.bound q < ((1/2:ℝ)^b)^2) :
    a.covers b q := by
  intro T d ht ho
  obtain ⟨r,hr,he⟩ := p.exact_optimal_rep ht ho
  have hm : a.e.best r := by rw [Data.best,a.obj]; exact (p.best_iff r).mpr hr
  have hp := a.e.pass_best q hm
  have hs := retained_trunc a.e hp
  rw [← a.all_survivors] at hs
  obtain ⟨v,hv,heq⟩ := hs
  refine ⟨v,hv,?_⟩
  dsimp only
  rw [heq]
  have ha := a.approximation.adm q r
  refine ⟨(a.finite _ _).1,(a.finite _ _).2,ha,?_,
    (p.act_le ha ht).trans_lt ((Real.sqrt_lt' (by positivity)).mpr ?_)⟩
  · have hz := (p.score_bounds a.e a.obj q).1
    change a.e.scoreAt q r ≤ a.e.z q+3*η q at hp
    exact (a.cost q r).trans (by linarith)
  rw [p.mse_same he]
  exact (a.action_bound hr).trans_lt hb

theorem linear_search :
    ∃ C D : ℕ, ∀ z, w.encloses z → ∀ b : ℕ, 1 ≤ b →
      ∃ q : ℕ, b ≤ q+1 ∧ q+1 ≤ C*b ∧ passes z b q ∧ (∀ j < q, ¬ passes z b j) ∧
        (∑ j ∈ Finset.range (q+1), (Machine.words (a.e.width j)).card) ≤
          (2:ℕ)^(D*b^2) ∧ a.covers b q := by
  obtain ⟨C,hC⟩ := w.first_bound
  refine ⟨C,(1+2*(100*w.A)^2)*C^2,?_⟩
  intro z hz b hb
  obtain ⟨q,hq,hj,hl⟩ := hC z hz b hb
  refine ⟨q,hq.1,hl,hq,hj,(a.description_count q).trans ?_,
    a.accepted_cover ((hz b q).1.trans_lt ((passes_iff _ _ _).mp hq).2)⟩
  rw [mul_assoc _ (C^2),← mul_pow]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
end Output
end Plan

theorem theorem_4_5_grid (p : Parameters) :
    ∃ (w : p.orderedModel.Plan) (a : w.Output) (z : ℕ → ℕ → ℚ) (C D : ℕ),
      w.encloses z ∧ ∀ b : ℕ, 1 ≤ b →
      ∃ q : ℕ, b ≤ q+1 ∧ q+1 ≤ C*b ∧ Plan.passes z b q ∧ (∀ j < q, ¬ Plan.passes z b j) ∧
        (∑ j ∈ Finset.range (q+1), (Machine.words (a.e.width j)).card) ≤ (2:ℕ)^(D*b^2) ∧
        a.covers b q := by
  obtain ⟨w⟩ := p.orderedModel.plan_exists
  obtain ⟨a⟩ := w.implementation p.exact_enumeration
  obtain ⟨z,hz⟩ := w.enclosures
  obtain ⟨C,D,h⟩ := a.linear_search
  exact ⟨w,a,z,C,D,hz,h z hz⟩
end Wits.Gaussian.Parameters

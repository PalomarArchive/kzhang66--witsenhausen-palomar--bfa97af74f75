/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GridUniform

@[expose] public section
/- Common growth and admissibility of both rational tables, including
   prescribed values. The two actions need not be continuous functions. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters
open Grid Search
set_option maxHeartbeats 900000
variable (p : Parameters)
def rationalStates : Prop := ∀ j, ∃ v : ℚ, p.x j = v
def tableBound := p.D+2*(p.σ+1)+3
theorem tableBound_pos : 0 ≤ p.tableBound := by
  have h : 0 ≤ p.D := p.family.hd.le
  unfold tableBound
  have := p.hs
  positivity

def firstTable (n : ℕ) (t : Bits) :=
  Grid.write p.x (fun j => down n (p.family.tests.V t j)) (sample n (p.T t)) n
def otherTable (n : ℕ) (t : Bits) := sample n (p.d t)

theorem grid_tables (hp : p.rationalStates) (n : ℕ) (t : Bits) :
    RationalStep (p.firstTable n t) ∧ RationalStep (p.otherTable n t) :=
  ⟨write_table hp _ (sample_table _ _) _,sample_table _ _⟩

def missed (n : ℕ) (x : ℝ) := ∀ j < n, x ≠ p.x j

theorem firstTable_out {n : ℕ} {x : ℝ} (hx : p.missed n x) (s : Bits) :
    p.firstTable n s x = sample n (p.T s) x := write_out _ _ _ hx

theorem firstTable_value (hi : Function.Injective p.x) {j n : ℕ} (hj : j < n) (s : Bits) :
    p.firstTable n s (p.x j) = down n (p.family.tests.V s j) := write_eq hi _ _ hj

theorem firstTable_bound (n : ℕ) (t : Bits) (x : ℝ) :
    |p.firstTable n t x| ≤ 2*|x|+p.tableBound := by
  have hd : 0 ≤ p.D := p.family.hd.le
  apply write_growth
  · intro y
    unfold tableBound
    linarith [p.hs,sample_growth n hd (p.decoded_bound t) y]
  intro j
  have h : |p.family.tests.V t j| ≤ 2*|p.x j|+p.D := by
    rw [Tests.V,abs_mul,abs_of_pos (p.family.tests.pos j)]
    exact mul_le_of_le_one_right (p.family.tests.pos j).le (value_unit _)
  unfold tableBound
  linarith [p.hs,round_bd n (p.family.tests.V t j)]

theorem otherTable_bound (n : ℕ) (t : Bits) (y : ℝ) :
    |p.otherTable n t y| ≤ 2*|y|+p.tableBound := by
  have hd : 0 ≤ p.D := p.family.hd.le
  have h := sample_growth n (by have := p.hs; positivity) (trial_bound p.hs (profile t)) y
  unfold tableBound otherTable d
  linarith

theorem growth_admissible {S h : ℝ → ℝ} (hm : Measurable S) (hd : Measurable h)
    {B : ℝ} (hb : 0 ≤ B) (hs : ∀ x, |S x| ≤ 2*|x|+B) (hh : ∀ y, |h y| ≤ 2*|y|+B) :
    Admissible p.source S h := by
  refine ⟨hm,hd,?_,?_⟩
  · have ht : Integrable (major B) p.source :=
      (p.source_moment.1.const_mul (4+2*B)).add (integrable_const _)
    apply ((ht.add p.source_moment.1).const_mul 2).mono'
      ((hm.sub measurable_id).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    change ‖(S x-x)^2‖ ≤ 2*(major B x+x^2)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    linarith [major_bound hb (hs x),sq_nonneg (S x+x)]
  · refine ((p.envelope_integrable B).const_mul 2).mono'
      (show Measurable (squareErr S h) by unfold squareErr;fun_prop).aestronglyMeasurable ?_
    filter_upwards with w
    change ‖(S w.1-h (S w.1+w.2))^2‖ ≤ 2*envelope B w
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    linarith [envelope_bound hb hs hh w,sq_nonneg (S w.1+h (S w.1+w.2))]

theorem grid_admissible (hp : p.rationalStates) (n : ℕ) (s : Bits) :
    Admissible p.source (p.firstTable n s) (p.otherTable n s) := by
  obtain ⟨a,b⟩ := p.grid_tables hp n s
  exact p.growth_admissible a.meas b.meas p.tableBound_pos (p.firstTable_bound n s)
    (p.otherTable_bound n s)

theorem grid_gap (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s x, |x| ≤ M → p.missed n x →
      |p.gap s x (p.firstTable n (cut n s) x)| < ε := by
  filter_upwards [p.uniform_grid_gap M he] with n hn
  intro s x hx ho
  rw [p.firstTable_out ho]
  exact hn s x hx

theorem grid_other (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s x, |x| ≤ M →
      |p.otherTable n (cut n s) x - p.d s x| < ε :=
  uniform_sample (f := p.d) p.d_joint M he

theorem grid_prescribed (hi : Function.Injective p.x) (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s,
      |p.firstTable n (cut n s) (p.x j) - p.family.tests.V s j| < ε := by
  let u (n : ℕ) (s : Bits) := |p.firstTable n (cut n s) (p.x j) - p.family.tests.V s j|
  suffices ∀ᶠ n in atTop, ∀ s ∈ (univ : Set Bits), u n s < ε by simpa [u] using this
  refine uniform_lt isCompact_univ ?_ he
  intro k t r hk _ _ ht
  have hc : Continuous (fun s => p.family.tests.V s j) := continuous_const.mul (strand_cont true j)
  have ha := down_limit hk ((hc.tendsto r).comp (cut_limit hk ht))
  have hb := (ha.sub ((hc.tendsto r).comp ht)).abs
  rw [sub_self,abs_zero] at hb
  apply hb.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop j)] with i hi'
  unfold u
  rw [p.firstTable_value hi hi']
  rfl
end Wits.Gaussian.Parameters

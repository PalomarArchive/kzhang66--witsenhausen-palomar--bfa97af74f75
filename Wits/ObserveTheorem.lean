/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveRadius

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

def points (s : Sizes) (q : ℕ) : List ℚ :=
  (List.range (count s q+1)).map (point (win s q) (count s q))
def bits (s : Sizes) (q : ℕ) := 5*count s q
def tolerance (s : Sizes) (q : ℕ) := (1/2:ℚ)^(bits s q)
def cost_limit (s : Sizes) := (1/2:ℚ)^s.offset
def constant (s : Sizes) := (2:ℚ)^s.offset

def effort (s : Sizes) := 5*mult s+1

variable {s : Sizes} {p : Parameters} {S T h d : ℝ → ℝ}

theorem linear_sizes (s : Sizes) (q : ℕ) :
    (points s q).length ≤ effort s*(q+1) ∧ bits s q ≤ effort s*(q+1) := by
  simp only [points,List.length_map,List.length_range,bits,effort]
  constructor <;> nlinarith [count_linear s q]

theorem controls_tol (s : Sizes) (q : ℕ) :
    (tolerance s q:ℝ) = (1/32:ℝ)^(count s q) ∧
    (tolerance s q:ℝ) = (1/2:ℝ)^(bits s q) := by
  unfold tolerance bits
  push_cast
  rw [pow_mul];norm_num

theorem precision (hg : Good p s) (q : ℕ)
    (ha : Admissible p.source S d)
    (ht : Admissible p.source T h) (ho : p.cost T h = p.optimum)
    (hc : delta p S d ≤ (cost_limit s:ℝ) * (1/2:ℝ)^(4*q))
    (hs : ∀ y ∈ points s q, |p.obs S y-p.obs T y| ≤ (tolerance s q:ℝ)) :
    p.act S d T h ≤ (1/2:ℝ)^q := by
  apply needed hg.bound ha ht ho (wide_ok hg q) (win_pos hg q)
    (le_refl (count s q))
  · simpa [cost_limit] using hc
  intro j hj
  rw [← (controls_tol s q).1]
  exact hs _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)

theorem computed_root (hg : Good p s) (ha : Admissible p.source S d)
    (ht : Admissible p.source T h) (ho : p.cost T h = p.optimum)
    (he : delta p S d ≤ 1) :
    p.act S d T h ≤ (constant s:ℝ) *
      Real.sqrt (Real.sqrt (delta p S d+gap p S T)) := by
  apply (fourth_root ha ht ho he).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hm : 1 ≤ (2:ℝ)^s.offset := one_le_pow₀ (by norm_num)
  have hn : 1 ≤ rawC p := by
    unfold rawC
    linarith [fine_pos p,amp_pos (budget p),residual_pos p]
  have hh : factor p ≤ (2:ℝ)^s.offset :=
    (le_mul_of_one_le_right (positive p).2.2.le hn).trans hg.bound
  simp only [constant,Rat.cast_pow,Rat.cast_ofNat]
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,Real.sqrt_le_iff.mpr ⟨by positivity,hh.trans (by rw [←pow_mul];exact le_self_pow₀ hm (by decide))⟩⟩

theorem theorem_4_7 {u : Oracle.Plant} (hu : Oracle.Matches u p) :
    let s := controls u
    0 < constant s ∧ 0 < cost_limit s ∧
    (∀ q, (points s q).length ≤ effort s*(q+1) ∧ bits s q ≤ effort s*(q+1)) ∧
    ∀ S d T h, Admissible p.source S d → Admissible p.source T h → p.cost T h = p.optimum →
      (delta p S d ≤ 1 → p.act S d T h ≤ (constant s:ℝ) *
        Real.sqrt (Real.sqrt (delta p S d+gap p S T))) ∧
      ∀ q, delta p S d ≤ (cost_limit s:ℝ) * (1/2:ℝ)^(4*q) →
        (∀ y ∈ points s q, |p.obs S y-p.obs T y| ≤ (1/2:ℝ)^(bits s q)) →
        p.act S d T h ≤ (1/2:ℝ)^q := by
  intro s
  have hg : Good p s := controls_ok hu
  refine ⟨by unfold constant;positivity,by unfold cost_limit;positivity,
    linear_sizes s,fun S d T h ha ht ho => ⟨computed_root hg ha ht ho,?_⟩⟩
  intro q he hs
  exact precision hg q ha ht ho he (fun y hy => (hs y hy).trans_eq (controls_tol s q).2.symm)

end Wits.Gaussian.Observe

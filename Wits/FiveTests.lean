/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CutoffTails

@[expose] public section
/- C.1 as one uniform threshold. A rational upper test with slack τ/4
   may use any rounding scheme satisfying the enclosure. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Wits.Gaussian.Cutoff
theorem Decay.max {f g : ℕ → ℝ} (h : Decay f) (k : Decay g) :
    Decay (fun i => max (f i) (g i)) := by
  obtain ⟨a,ha,hf⟩ := h
  obtain ⟨b,hb,hg⟩ := k
  refine ⟨min a b,lt_min ha hb,?_⟩
  filter_upwards [hf,hg] with i h1 h2
  apply max_le (h1.trans _) (h2.trans _)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg _))
end Wits.Gaussian.Cutoff

namespace Wits.Gaussian.Parameters
open Search Grid Cutoff
set_option maxHeartbeats 900000
variable (p : Parameters)
def cutoffTest (m : ℕ) :=
  max (costTest p.σ m) (max (p.modulus m*m*(1/2:ℝ)^(gridN m))
    (max ((1/2:ℝ)^(gridN m)+(2:ℝ)^(-(m:ℝ)^2/64))
    (max (∫ x, p.srcTail m x ∂p.source) (∫ z, tail m (p.σ+1) z ∂noise))))
def startOK (u : ℕ) := 8*(1+(p.σ+1)+p.D) < (u:ℝ)
def testEncloses (z : ℕ → ℕ → ℚ) : Prop :=
  ∀ q m, p.cutoffTest m ≤ (z q m:ℝ) ∧ (z q m:ℝ) ≤ p.cutoffTest m+tau q/4

theorem cutoff_decay : Decay p.cutoffTest :=
  (receiver_decay p.σ).max ((rounding_decay p).max (omitted_decay.max
    ((source_decay p).max (noise_decay (s := p.σ+1) (by have := p.hs;positivity)))))

theorem linear_threshold :
    ∃ L : ℕ, 0 < L ∧ ∀ q m : ℕ, L*(q+1) ≤ m^2 → p.cutoffTest m ≤ tau q/2 :=
  p.cutoff_decay.threshold

theorem checks_of_test {q m : ℕ} (hs : p.startOK m) (h : q+1 ≤ m^2)
    (hu : p.cutoffTest m ≤ tau q) : p.Checks q m := by
  simp only [cutoffTest,max_le_iff] at hu
  obtain ⟨h1,h2,h3,h4,h5⟩ := hu
  refine ⟨hs,h,?_,h2,h3,h4,h5⟩
  rw [precision,le_div_iff₀ (by have := p.hs;positivity),mul_comm]
  exact h1

theorem start_exists : ∃ u, p.startOK u := exists_nat_gt _

theorem start_positive {u : ℕ} (hu : p.startOK u) : 0 < u := by
  have hs := p.hs
  have hd : 0 < p.D := p.family.hd
  exact Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity : 0 < 8*(1+(p.σ+1)+p.D)) hu)

theorem start_later {u m : ℕ} (hu : p.startOK u) (h : u ≤ m) : p.startOK m :=
  lt_of_lt_of_le hu (Nat.cast_le.mpr h)

theorem rounded_test : ∃ z, p.testEncloses z := by
  have ht (q : ℕ) : ∃ n, mesh n ≤ tau q/8 :=
    (mesh_zero.eventually (ge_mem_nhds (by have := tau_pos q;positivity : 0 < tau q/8))).exists
  choose n hn using ht
  refine ⟨fun q m => down (n q) (p.cutoffTest m) + 1/((n q:ℚ)+1),?_⟩
  intro q m
  have h := abs_le.mp (down_error (n q) (p.cutoffTest m))
  have h1 := hn q
  unfold mesh at h h1
  push_cast
  constructor <;> linarith [h.1,h.2]

theorem all_large_pass {z : ℕ → ℕ → ℚ} (hz : p.testEncloses z) :
    ∃ L : ℕ, 0 < L ∧ ∀ q m : ℕ, L*(q+1) ≤ m^2 →
      q+1 ≤ m^2 ∧ (z q m:ℝ) < tau q := by
  obtain ⟨L,hL,ht⟩ := p.linear_threshold
  refine ⟨L,hL,?_⟩
  intro q m hm
  exact ⟨(Nat.le_mul_of_pos_left (q+1) hL).trans hm,by linarith [(hz q m).2,ht q m hm,tau_pos q]⟩
end Wits.Gaussian.Parameters

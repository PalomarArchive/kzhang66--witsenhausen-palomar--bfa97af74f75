/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OracleCover

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Complexity
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

def Exp (f : ℕ → ℚ) : Prop := ∃ C : ℕ, ∀ q, 0 ≤ f q ∧ f q ≤ 2^(C*(q+1))

namespace Exp
variable {f g : ℕ → ℚ}
theorem from_le (h : Exp f) (hg : ∀ i, 0 ≤ g i) (hfg : ∀ i, g i ≤ f i) : Exp g := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun i => ⟨hg i,(hfg i).trans (hC i).2⟩⟩
theorem const {c : ℚ} (hc : 0 ≤ c) : Exp (fun _ => c) := by
  obtain ⟨k,hk⟩ := exists_nat_gt c
  refine ⟨k,fun i => ⟨hc,hk.le.trans ?_⟩⟩
  have he : k ≤ 2^k := Nat.lt_two_pow_self.le
  exact_mod_cast he.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_right _ (Nat.succ_pos i)))

theorem add (h : Exp f) (k : Exp g) : Exp (fun n => f n + g n) := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb⟩ := k
  refine ⟨A+B+1,fun n => ⟨add_nonneg (ha n).1 (hb n).1,?_⟩⟩
  have h1 : f n ≤ 2^((A+B)*(n+1)) := (ha n).2.trans (by apply pow_le_pow_right₀ (by norm_num);gcongr;omega)
  have h2 : g n ≤ 2^((A+B)*(n+1)) := (hb n).2.trans (by apply pow_le_pow_right₀ (by norm_num);gcongr;omega)
  apply (add_le_add h1 h2).trans
  rw [←mul_two,←pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

theorem mul (h : Exp f) (k : Exp g) : Exp (fun n => f n*g n) := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb⟩ := k
  refine ⟨A+B,fun n => ⟨mul_nonneg (ha n).1 (hb n).1,?_⟩⟩
  rw [add_mul,pow_add]
  exact mul_le_mul (ha n).2 (hb n).2 (hb n).1 (by positivity)

theorem sq (h : Exp f) : Exp (fun n => (f n)^2) := by
  simpa only [pow_two] using h.mul h

theorem ceil (h : Exp f) : Exp (fun n => (⌈f n⌉₊:ℚ)) := by
  have hf (i : ℕ) : 0 ≤ f i := by obtain ⟨C,hc⟩ := h; exact (hc i).1
  exact (h.add (const zero_le_one)).from_le (fun _ => by positivity)
    (fun i => (Nat.ceil_lt_add_one (hf i)).le)

theorem dyadic {u : ℕ → ℕ} {A : ℕ} (hu : ∀ q, u q ≤ A*(q+1)) :
    Exp (fun q => (2:ℚ)^(u q)) := by
  exact ⟨A,fun q => ⟨by positivity,pow_le_pow_right₀ (by norm_num) (hu q)⟩⟩

theorem linear {u : ℕ → ℕ} {A : ℕ} (hu : ∀ q, u q ≤ A*(q+1)) : Exp (fun q => (u q:ℚ)) := by
  apply (dyadic hu).from_le (fun _ => by positivity)
  intro i
  exact_mod_cast (Nat.lt_two_pow_self : u i < 2^(u i)).le

theorem third {u : ℕ → ℕ} {A : ℕ} (hu : ∀ q, u q ≤ A*(q+1)) :
    Exp (fun q => (3:ℚ)^(u q)) := by
  refine ⟨2*A,fun q => ⟨by positivity,?_⟩⟩
  rw [mul_assoc,pow_mul]
  exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℚ) ≤ 2^2) (u q)).trans
    (pow_le_pow_right₀ (by norm_num) (hu q))

end Exp

end Wits.Gaussian.Complexity

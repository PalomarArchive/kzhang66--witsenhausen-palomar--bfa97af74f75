/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SizeTotal
public import Wits.Program

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.BitCost
open Parameters Search Grid Cutoff Quad Complexity RationalOrder
set_option maxHeartbeats 700000
variable {ι κ : Type} {q : ι → ℕ} {f g : ι → ℚ} {n m : ι → ℕ} {C : ℕ} {c : ℚ}

def Small (q : ι → ℕ) (f : ι → ℚ) := ∃ C : ℕ, ∀ i, |f i| ≤ 2^(C*(q i+1))
def Few (q n : ι → ℕ) := Small q (fun i => (n i:ℚ))
namespace Small
theorem of_exp {F : ℕ → ℚ} (h : Exp F) (q : ι → ℕ) : Small q (fun i => F (q i)) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun i => (abs_of_nonneg (hC _).1).trans_le (hC _).2⟩

theorem restrict (h : Small q f) (π : κ → ι) : Small (q ∘ π) (f ∘ π) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun i => hC (π i)⟩

theorem bound (h : Small q g) (hf : ∀ i, |f i| ≤ g i) : Small q f := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun i => (hf i).trans ((le_abs_self _).trans (hC i))⟩

theorem abs (h : Small q f) : Small q (fun i => |f i|) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun i => by rw [abs_abs];exact hC i⟩

theorem const (c : ℚ) : Small q (fun _ => c) := by
  obtain ⟨C,hC⟩ := Exp.const (abs_nonneg c)
  exact ⟨C, fun i => (hC (q i)).2⟩

theorem mul (h : Small q f) (h' : Small q g) : Small q (fun i => f i*g i) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := h'
  exact ⟨C+D,fun i => by rw [add_mul,pow_add,abs_mul];gcongr;exact hC _;exact hD _⟩

theorem add (h : Small q f) (h' : Small q g) : Small q (fun i => f i+g i) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := h'
  refine ⟨C+D+1,fun i => ?_⟩
  have h1 : |f i| ≤ 2^((C+D)*(q i+1)) :=
    (hC i).trans (pow_le_pow_right₀ (by norm_num) (by gcongr;omega))
  have h2 : |g i| ≤ 2^((C+D)*(q i+1)) :=
    (hD i).trans (pow_le_pow_right₀ (by norm_num) (by gcongr;omega))
  apply ((abs_add_le _ _).trans (add_le_add h1 h2)).trans
  rw [← mul_two,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

theorem neg (h : Small q f) : Small q (fun i => -f i) :=
  h.abs.bound (fun _ => (abs_neg _).le)
theorem sub (h : Small q f) (h' : Small q g) : Small q (fun i => f i-g i) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem div (h : Small q f) (c : ℚ) : Small q (fun i => f i/c) := by
  simpa only [div_eq_mul_inv] using h.mul (const c⁻¹)
theorem pow (h : Small q f) (n : ℕ) : Small q (fun i => f i^n) := by
  induction n with
  | zero => simp only [pow_zero];exact const _
  | succ n ih => simpa only [pow_succ] using ih.mul h
theorem ceil (h : Small q f) : Few q (fun i => ⌈f i⌉₊) := by
  refine (h.abs.add (const 1)).bound (fun i => ?_)
  rw [abs_of_nonneg (by positivity : (0:ℚ) ≤ ⌈f i⌉₊)]
  exact (Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self (f i)))).trans
    (Nat.ceil_lt_add_one (abs_nonneg _)).le
end Small

end Wits.Gaussian.BitCost

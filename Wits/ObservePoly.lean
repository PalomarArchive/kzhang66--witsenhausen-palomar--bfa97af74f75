/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveMass

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

inductive Poly (n : ℕ) : (ℝ → ℝ) → Prop where
  | term (a : ℝ) (i : ℕ) (le : i ≤ n) : Poly n (fun x => a*x^i)
  | add {f g : ℝ → ℝ} (p : Poly n f) (q : Poly n g) : Poly n (fun x => f x + g x)

variable {n : ℕ} {f g : ℝ → ℝ}
theorem Poly.C (n : ℕ) (a : ℝ) : Poly n (fun _ => a) := by
  simpa using Poly.term a 0 (Nat.zero_le n)
theorem Poly.mul (hf : Poly n f) (b : ℝ) : Poly n (fun x => b*f x) := by
  induction hf with
  | term a i hi => simpa only [mul_assoc] using Poly.term (b*a) i hi
  | add _ _ h1 h2 => simpa only [mul_add] using h1.add h2
theorem Poly.sub (hf : Poly n f) (hg : Poly n g) : Poly n (fun x => f x-g x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.mul (-1))
theorem Poly.up (hf : Poly n f) : Poly (n+1) f := by
  induction hf with
  | term a i hi => exact Poly.term a i (by omega)
  | add _ _ h1 h2 => exact h1.add h2
theorem Poly.X (hf : Poly n f) : Poly (n+1) (fun x => x*f x) := by
  induction hf with
  | term a i hi =>
    convert Poly.term a (i+1) (Nat.succ_le_succ hi) using 1
    funext x;ring
  | add _ _ h1 h2 => simpa only [mul_add] using h1.add h2

def roots (v : ℕ → ℝ) (i : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => (x-v i)*roots v (i+1) n x

theorem roots_end (v : ℕ → ℝ) (i n : ℕ) (x : ℝ) :
    roots v i (n+1) x = (x-v (i+n))*roots v i n x := by
  induction n generalizing i with
  | zero => simp [roots]
  | succ n ih =>
    change (x-v i)*roots v (i+1) (n+1) x = (x-v (i+(n+1)))*((x-v i)*roots v (i+1) n x)
    rw [ih (i+1),show i+1+n=i+(n+1) by omega];ring

theorem poly_roots (v : ℕ → ℝ) (i n : ℕ) : Poly n (roots v i n) := by
  induction n generalizing i with
  | zero => exact Poly.C 0 1
  | succ n ih =>
    have h := ih (i+1)
    simpa only [roots,sub_mul] using h.X.sub (h.up.mul (v i))

theorem strip_roots (v : ℕ → ℝ) (i n : ℕ) :
    Poly n (fun x => x^(n+1)-roots v i (n+1) x) := by
  induction n generalizing i with
  | zero => simpa [roots] using Poly.C 0 (v i)
  | succ n ih =>
    have h := (ih (i+1)).X.add ((poly_roots v (i+1) (n+1)).mul (v i))
    convert h using 1
    funext x
    rw [roots];ring

theorem Poly.reduce (v : ℕ → ℝ) (hf : Poly (n+1) f) :
    ∃ a : ℝ, ∀ i, Poly n (fun x => f x-a*roots v i (n+1) x) := by
  induction hf with
  | term a j hj =>
    by_cases h : j ≤ n
    · exact ⟨0,fun i => by simpa using Poly.term a j h⟩
    have he : j = n+1 := by omega
    subst j
    exact ⟨a,fun i => by simpa only [mul_sub] using (strip_roots v i n).mul a⟩
  | add _ _ h1 h2 =>
    obtain ⟨a,ha⟩ := h1
    obtain ⟨b,hb⟩ := h2
    refine ⟨a+b,fun i => ?_⟩
    convert (ha i).add (hb i) using 1
    funext x;ring
theorem Poly.flat (hf : Poly 0 f) (x y : ℝ) : f x = f y := by
  induction hf with
  | term a i hi => simp [show i = 0 by omega]
  | add _ _ h1 h2 => simp only [h1,h2]

theorem roots_zero (v : ℕ → ℝ) (n i j : ℕ) (ha : i ≤ j) (hb : j < i+n) :
    roots v i n (v j) = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [roots]
    by_cases h : j = i
    · simp [h]
    simp only [ih (i+1) (by omega) (by omega),mul_zero]

end Wits.Gaussian.Observe

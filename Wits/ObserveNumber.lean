/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveSample
public import Wits.OracleBudget

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

inductive Expr where
  | num (n : ℕ)
  | sig
  | peak
  | add (a b : Expr)
  | mul (a b : Expr)
  | power (a : Expr) (n : ℕ)
  | half (a : Expr)
  | divk (a : Expr)
  | divK (a : Expr)
  | div2K (a : Expr)
  | exponential (a : Expr)

noncomputable def Expr.value (p : Parameters) : Expr → ℝ
  | .num n => n
  | .sig => p.σ
  | .peak => p.maxDensity
  | .add a b => a.value p + b.value p
  | .mul a b => a.value p * b.value p
  | .power a n => (a.value p)^n
  | .half a => a.value p/2
  | .divk a => a.value p/p.k
  | .divK a => a.value p/p.k^2
  | .div2K a => a.value p/(2*p.k^2)
  | .exponential a => Real.exp (a.value p)

def Expr.eval (u : Oracle.Plant) : Expr → ℕ
  | .num n => n
  | .sig => ⌈Oracle.size u.s⌉₊
  | .peak => ⌈(Oracle.base u.s u.hs)⁻¹⌉₊
  | .add a b => a.eval u + b.eval u
  | .mul a b => a.eval u * b.eval u
  | .power a n => (a.eval u)^n
  | .half a => a.eval u
  | .divk a => a.eval u * ⌈(Oracle.base u.k u.hk)⁻¹⌉₊
  | .divK a => a.eval u * ⌈(Oracle.base u.k u.hk)⁻¹⌉₊^2
  | .div2K a => a.eval u * ⌈(Oracle.base u.k u.hk)⁻¹⌉₊^2
  | .exponential a => 3^a.eval u

theorem ceil_rat (x : ℚ) : (x:ℝ) ≤ (⌈x⌉₊:ℝ) := by exact_mod_cast Nat.le_ceil x

theorem expr_bound {p : Parameters} {u : Oracle.Plant} (h : Oracle.Matches u p)
    (a : Expr) : 0 ≤ a.value p ∧ a.value p ≤ (a.eval u:ℝ) := by
  have hk := p.hk
  have hs := p.hs
  have hi : p.k⁻¹ ≤ (⌈(Oracle.base u.k u.hk)⁻¹⌉₊:ℝ) := by
    apply le_trans _ (ceil_rat _)
    rw [Rat.cast_inv]
    exact (inv_le_inv₀ hk (by exact_mod_cast Oracle.base_pos u.k u.hk)).mpr (h.k.floor u.hk)
  induction a with
  | num n => exact ⟨Nat.cast_nonneg n,le_rfl⟩
  | sig => exact ⟨hs.le,(le_abs_self _).trans (h.s.bound.trans (ceil_rat _))⟩
  | peak =>
    refine ⟨p.maxDensity_nn,(Quad.density_coarse p).trans (le_trans ?_ (ceil_rat _))⟩
    rw [Rat.cast_inv]
    exact (inv_le_inv₀ hs (by exact_mod_cast Oracle.base_pos u.s u.hs)).mpr (h.s.floor u.hs)
  | add a b ha hb =>
    simp only [Expr.value,Expr.eval,Nat.cast_add]
    exact ⟨add_nonneg ha.1 hb.1,add_le_add ha.2 hb.2⟩
  | mul a b ha hb =>
    simp only [Expr.value,Expr.eval,Nat.cast_mul]
    exact ⟨mul_nonneg ha.1 hb.1,mul_le_mul ha.2 hb.2 hb.1 (Nat.cast_nonneg _)⟩
  | power a n ha =>
    simp only [Expr.value,Expr.eval,Nat.cast_pow]
    exact ⟨pow_nonneg ha.1 n,pow_le_pow_left₀ ha.1 ha.2 n⟩
  | half a ha =>
    simp only [Expr.value,Expr.eval]
    constructor <;> linarith [ha.1,ha.2]
  | divk a ha =>
    simp only [Expr.value,Expr.eval,Nat.cast_mul,div_eq_mul_inv]
    exact ⟨mul_nonneg ha.1 (by positivity),mul_le_mul ha.2 hi (by positivity) (by positivity)⟩
  | divK a ha =>
    simp only [Expr.value,Expr.eval,Nat.cast_mul,Nat.cast_pow,div_eq_mul_inv,←inv_pow]
    exact ⟨mul_nonneg ha.1 (by positivity),mul_le_mul ha.2
      (pow_le_pow_left₀ (by positivity) hi 2) (by positivity) (by positivity)⟩
  | div2K a ha =>
    simp only [Expr.value,Expr.eval,Nat.cast_mul,Nat.cast_pow]
    refine ⟨div_nonneg ha.1 (by positivity),
      (div_le_div_of_nonneg_left ha.1 p.Kpos (by linarith [p.Kpos] : p.k^2 ≤ 2*p.k^2)).trans ?_⟩
    rw [div_eq_mul_inv,←inv_pow]
    exact mul_le_mul ha.2 (pow_le_pow_left₀ (by positivity) hi 2) (by positivity) (by positivity)
  | exponential a ha =>
    simp only [Expr.value,Expr.eval,Nat.cast_pow,Nat.cast_ofNat]
    exact ⟨(Real.exp_pos _).le,Quad.exponential_upper ha.2⟩

end Wits.Gaussian.Observe

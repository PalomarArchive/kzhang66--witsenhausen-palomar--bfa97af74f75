/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14RegularRate

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Central Fine Function V13.Inverse V13.Refit
variable {p : Parameters} {a b l t v x y q ε c d z r w N : ℝ} {S T P : ℝ → ℝ}
variable {n i j m : ℕ} {C D : Finset ℝ}

theorem cum_cont (p : Parameters) (q : ℝ) : Continuous (bandCum p q) := by
  apply continuous_tsum (f := fun j x => bandPart p q x j)
    (fun j => by unfold bandPart;fun_prop) (band_series p q).1
  intro j x
  rw [Real.norm_eq_abs,abs_of_nonneg (part_bounds p q x j).1]
  exact (part_bounds p q x j).2

def edgeMass (p : Parameters) (T : ℝ → ℝ) (a b : ℝ) :=
  bandCum p (2*p.σ) (leftLim T b) - bandCum p (2*p.σ) (rightLim T a)

theorem trim_edges (ht : T ∈ p.canonical) (hab : a < b) (hk : Ioo a b ⊆ clear T)
    (he : 0 < ε) :
    ∃ l r, a < l ∧ l < r ∧ r < b ∧ Icc l r ⊆ clear T ∧
      edgeMass p T a l < ε ∧ edgeMass p T r b < ε := by
  have hm := (V13.Tail.self_best ht).strict.monotone
  obtain ⟨x,hx,hx'⟩ := exists_between hab
  have hc := cum_cont p (2*p.σ)
  have h1 := (hc.tendsto _).comp (hm.tendsto_rightLim a)
  have h2 := (hc.tendsto _).comp (hm.tendsto_leftLim b)
  obtain ⟨l,hl,hl'⟩ := ((show ∀ᶠ l in 𝓝[>] a, l ∈ Ioo a x from Ioo_mem_nhdsGT hx).and (h1.eventually_lt_const
    (lt_add_of_pos_right _ he))).exists
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r in 𝓝[<] b, r ∈ Ioo x b from Ioo_mem_nhdsLT hx').and (h2.eventually
    (lt_mem_nhds (sub_lt_self _ he)))).exists
  have hi : Icc l r ⊆ clear T := fun _ hv => hk
    ⟨hl.1.trans_le hv.1,hv.2.trans_lt hr.2⟩
  have hlr := hl.2.trans hr.1
  refine ⟨l,r,hl.1,hlr,hr.2,hi,?_,?_⟩
  · rw [edgeMass,(clear_traces ht (hi (left_mem_Icc.mpr hlr.le))).1]
    exact sub_lt_iff_lt_add'.mpr hl'
  rw [edgeMass,(clear_traces ht (hi (right_mem_Icc.mpr hlr.le))).2]
  exact sub_lt_comm.mp hr'

def allowance (p : Parameters) (r : ℝ) :=
  jumpConstant p (2*p.σ) * (1+r)^2 + 4*r + 2*V13.Knots.cap p (2*p.σ) + 5

theorem slack_cost (hN : 0 < N) (hw : 0 < w)
    (h : z ≤ w^5/(⌈N*w⌉₊:ℝ)^4) : N^4*z ≤ w := by
  have hc := Nat.ceil_pos.mpr (mul_pos hN hw)
  have hh := (le_div_iff₀ (by positivity)).mp h
  apply le_of_mul_le_mul_left _ (show 0 < (⌈N*w⌉₊:ℝ)^4 by positivity)
  have hb := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos hN hw).le (Nat.le_ceil (N*w)) 4) hw.le
  rw [mul_pow] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left hh (pow_nonneg hN.le 4)]

end Wits.Gaussian.V14

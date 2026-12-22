/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineInterval
public import Wits.FineOuter

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {C d f W e : ℝ} {I J : Set ℝ} {M : ℕ}

theorem tail_supply (ht : T ∈ p.canonical) (he : 0 < e) :
    ∃ a b, a ≤ b ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), Can p T (Ioc a b)ᶜ e t := by
  let D := Real.sqrt (1152*p.σ^2/e)
  have hd : 0 < D := by have := p.hs;unfold D;positivity
  have hd' : e*D^2 = 1152*p.σ^2 := by
    unfold D
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ he.ne']
  let q := min (1/4:ℝ) (e/(4*(D+1)))
  have hq : 0 < q := by unfold q;positivity
  have hq' : q < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  have hb := (le_div_iff₀ (by positivity : 0 < 4*(D+1))).mp (show q ≤ _ from min_le_right _ _)
  obtain ⟨a,b,hab,hcount⟩ := outside_counts p T hq hq'
  refine ⟨a,b,hab,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < min 1 (e/4) by positivity))] with t hx hx'
  change 0 < t at hx
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (show t < min 1 (e/4) from hx')
  let n := pieces D t
  let m := ⌊(n:ℝ)*q⌋₊+1
  have hn : 0 < n := Nat.succ_pos _
  have hn' : D ≤ (n:ℝ)*t ∧ (n:ℝ)*t ≤ D+t := pieces_size hd.le hx
  have hm : (n:ℝ)*q < m := by
    rw [show m = _+1 from rfl,Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  have hm' : (m:ℝ) ≤ (n:ℝ)*q+1 := by
    unfold m
    rw [Nat.cast_succ]
    exact add_le_add_left (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)*q)) 1
  refine ⟨2*m,?_,(tail_code ht hn (hcount n hn m hm)).mono le_rfl ?_⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right hm' hx.le,
      mul_le_mul_of_nonneg_right (hn'.2.trans (add_le_add_right h1.le D)) hq.le,h2,hb]
  rw [div_le_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hn'.1 2)
    (by positivity : 0 ≤ p.k^2*e)
  linarith only [hh,congrArg (fun x => p.k^2*x) hd']

theorem global_supply (ht : T ∈ p.canonical) :
    Supply p T univ (∫ x, mass p T x) := by
  intro B hB
  let e := (B-(∫ x, mass p T x))/2
  have he : 0 < e := by unfold e;linarith
  obtain ⟨a,b,hab,hc⟩ := tail_supply ht he
  have hl : bill p T a b ≤ ∫ x, mass p T x :=
    setIntegral_le_integral (mass_integrable ht) (.of_forall (mass_nn ht))
  filter_upwards [hc,interval_supply ht hab (B-e) (by unfold e;linarith)] with t h1 h2
  have h := h2.union h1 ht measurableSet_Ioc measurableSet_Ioc.compl disjoint_compl_right
  rw [union_compl_self,sub_add_cancel] at h
  exact h

end Wits.Gaussian.Fine

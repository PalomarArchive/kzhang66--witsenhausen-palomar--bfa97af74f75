/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineExhaust
public import Wits.ResolutionFree

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}

variable {L : ℕ → ℕ} {U D : ℕ → ℝ → ℝ} {q : ℕ → Bits}
def priced (p : Parameters) (L : ℕ → ℕ) (U D : ℕ → ℝ → ℝ) (n : ℕ) : ℝ :=
  (L n : ℝ)^2*(p.cost (U n) (D n) - p.optimum)

theorem compact_lower (ht : p.T r ∈ p.canonical)
    (hl : Tendsto L atTop atTop) (hq : Tendsto q atTop (𝓝 r))
    (ha : ∀ n, Admissible p.source (U n) (D n))
    (hv : ∀ n, levels (L n) (U n))
    (he : ∀ n, p.d (q n) = p.fit (U n) ∨ p.d (q n) = D n)
    (hc : IsCompact K) (hk : K ⊆ clear (p.T r)) (hα : α ∈ Ico (0:ℝ) 1) :
    ∀ᶠ n in atTop, p.k^2/12*(α*(∫ x in K, mass p (p.T r) x))^3 ≤ priced p L U D n := by
  let z := α*(∫ x in K, mass p (p.T r) x)
  have hz : 0 ≤ z := mul_nonneg hα.1 (integral_nonneg (mass_nn ht))
  let t := fun n => z/(2*(L n:ℝ))
  have h1 : Tendsto (fun n => (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hl
  have h2 : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (h1.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  filter_upwards [(hq.prodMk_nhds h2).eventually (compact_floor ht hc hk hα.2),
    hl.eventually (eventually_gt_atTop 0)] with n hn hN
  have hn' : 0 < (L n:ℝ) := by exact_mod_cast hN
  have h := hn (U n) (D n) (ha n) (he n) (div_nonneg hz (by positivity)) _ (hv n)
  change p.k^2*(t n)^2*z ≤ _ + (L n:ℝ)*(p.k^2*(4/3)*(t n)^3) at h
  have heq : p.k^2/12*z^3 = (L n:ℝ)^2*
      (p.k^2*(t n)^2*z - (L n:ℝ)*(p.k^2*(4/3)*(t n)^3)) := by
    unfold t
    field_simp
    ring
  exact heq.le.trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr h) (sq_nonneg _))

theorem mass_integrable (ht : T ∈ p.canonical) : Integrable (mass p T) := by
  obtain ⟨r,hr,rfl⟩ := p.canonical_stream ht
  have hk := p.Kpos
  apply mass_integrable_of (C := 1+96*96*p.σ^2) ht
  intro j
  let L := fun n : ℕ => n+1
  have hL : Tendsto L atTop atTop := tendsto_add_atTop_nat 1
  have hp (n) : 0 < L n := Nat.succ_pos _
  obtain ⟨n,hn⟩ := (compact_lower ht hL tendsto_const_nhds
    (fun n => Resolution.free_admissible ht (hp n))
    (fun n => Resolution.free_levels p _ (hp n))
    (fun _ => .inr (p.in_canonical hr).2.symm)
    (core_compact _ j) (core_clear _ j) (by norm_num : (1/2:ℝ) ∈ Ico (0:ℝ) 1)).exists
  have hb := (lt_div_iff₀ (by have := hp n; positivity)).mp (Resolution.free_cost ht (hp n))
  unfold priced at hn
  let X := ∫ x in core (p.T r) j, mass p (p.T r) x
  have hc : X^3 ≤ 96*96*p.σ^2 := by
    apply le_of_mul_le_mul_left _ hk
    unfold X
    linarith only [hn,hb]
  change X ≤ _
  by_cases hx : X ≤ 1
  · exact hx.trans (le_add_of_nonneg_right (by positivity))
  have he : 0 ≤ (X-1)*(X^2+X) := mul_nonneg (by linarith) (by nlinarith)
  linarith

end Wits.Gaussian.Fine

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineSlice
public import Wits.FineContact

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {U H : ℕ → ℝ → ℝ} {L : ℕ → ℕ} {V : ℝ → ℝ}
variable {I : Set ℝ} {c M q : ℝ}

def total (p : Parameters) (T : ℝ → ℝ) := ∫ x, mass p T x
theorem two_scales (ht : T ∈ p.canonical) (hl : Tendsto L atTop atTop)
    (hu : ∀ n, Admissible p.source (U n) (p.fit T) ∧ levels (L n) (U n) ∧ Monotone (U n))
    (he : Tendsto (fun n => (L n:ℝ)^2*(p.cost (U n) (p.fit T)-p.optimum)) atTop (𝓝 (A p T)))
    (hq : Tendsto (fun n => share (L n) (U n) (Ioc a b)) atTop (𝓝 q))
    (hc : 0 < c) (j : ℕ) (ha : α < 1) :
    3*c^2*(α*used p T j (Ioc a b)) + 3*(total p T)^2*(α*used p T j (Ioc a b)ᶜ) ≤
    (total p T)^3 + 2*c^3*q + 2*(total p T)^3*(1-q) := by
  let M := total p T
  have hm : 0 < M := mass_positive ht
  have hd : Tendsto (fun n => 2/(L n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hl)
  have hf := ((he.const_mul (12/p.k^2)).add (hq.const_mul (2*c^3))).add
    (((hq.const_sub 1).add hd).const_mul (2*M^3))
  have hh : 12/p.k^2*A p T = (total p T)^3 := by
    unfold A total
    have := p.Kpos
    have hk0 := p.hk
    have hs0 := p.hs
    field_simp
  rw [add_zero,hh] at hf
  apply ge_of_tendsto hf
  filter_upwards [hl.eventually (slice_scaled (I := Ioc a b) ht j ha measurableSet_Ioc hc),
    hl.eventually (slice_scaled (I := (Ioc a b)ᶜ) ht j ha measurableSet_Ioc.compl hm),
    hl.eventually (eventually_gt_atTop 0)] with n h1 h2 hn
  obtain ⟨hs,hN,hs'⟩ := hu n
  have h3 := mul_le_mul_of_nonneg_left (share_sum hN hs' hn a b)
    (by positivity : 0 ≤ 2*M^3)
  have hh' := paid_total ht hs hN (measurableSet_Ioc (a := a) (b := b))
  have h4 := h1 (U n) hs.sig hN
  have h5 := h2 (U n) hs.sig hN
  unfold M at *
  linarith only [h3,hh',h4,h5]

end Wits.Gaussian.Fine

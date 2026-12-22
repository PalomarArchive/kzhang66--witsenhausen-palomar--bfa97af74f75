/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineIntegrate

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search
variable {p : Parameters} {r s : Bits} {x u v A α : ℝ} {K : Set ℝ}

def priceOn (p : Parameters) (T : ℝ → ℝ) (K : Set ℝ) :=
  sInf ((fun x => p.k^2*dens p x / deriv T x) '' K)

theorem price_slack {T : ℝ → ℝ} (p : Parameters) (hne : K.Nonempty)
    (hk : K ⊆ clear T) {ε : ℝ} (he : ε ∈ Ioo (0:ℝ) 1) :
    0 ≤ (1-ε)*priceOn p T K ∧
    ∀ x ∈ K, (1-ε)*priceOn p T K < p.k^2*dens p x / deriv T x := by
  let w := fun x => p.k^2*dens p x/deriv T x
  have hw (x) (hx : x ∈ K) : 0 < w x := div_pos (mul_pos p.Kpos (d_pos p x)) (hk hx).2
  have hl : 0 ∈ lowerBounds (w '' K) := by
    rintro _ ⟨x,hx,rfl⟩;exact (hw x hx).le
  have h1 := sub_pos.mpr he.2
  refine ⟨mul_nonneg h1.le (le_csInf (hne.image w) hl),?_⟩
  intro x hx
  have hu : priceOn p T K ≤ w x := csInf_le ⟨0,hl⟩ (mem_image_of_mem w hx)
  exact (mul_le_mul_of_nonneg_left hu h1.le).trans_lt
    (mul_lt_of_lt_one_left (hw x hx) (sub_lt_self _ he.1))

theorem gap_as_excess (p : Parameters) (r : Bits) (x v : ℝ) :
    p.gap r x v = p.excess (p.d r) x v := by
  rw [Parameters.excess,p.minimum_eq]
  rfl

theorem excess_lower {S h : ℝ → ℝ} (ha : Admissible p.source S h) (he : p.d s = p.fit S) :
    Integrable (fun x => dens p x * p.excess (p.fit S) x (S x)) ∧
    (∫ x, dens p x * p.excess (p.fit S) x (S x)) ≤ p.cost S h - p.optimum := by
  obtain ⟨hi,_,hu⟩ := gap_estimate ha (.inl he)
  simp_rw [gap_as_excess,he] at hi hu
  exact ⟨hi,hu⟩

end Wits.Gaussian.V14

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14CompactRate
public import Wits.V14BendExhaust

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search V13.Design
variable {p : Parameters} {T S H : ℝ → ℝ} {K : Set ℝ}
variable {a b t w ε δ : ℝ} {C : Finset ℝ}
variable {α x : ℝ} {I : Set ℝ}
open V13.Design.Mesh
variable {U Hs : ℕ → ℝ → ℝ} {D : ℕ → Finset ℝ} {F : ℝ → ℝ}
variable {M : ℕ → ℕ} {B z : ℝ}

def scale (p : Parameters) (M : ℕ → ℕ) (U Hs : ℕ → ℝ → ℝ) (n : ℕ) :=
  (M n:ℝ)^4 * (p.cost (U n) (Hs n) - p.optimum)

theorem tangent_scaled {m d N y : ℝ} (hm : 0 < m) (hd : d ≤ m) (hz : 0 ≤ z)
    (h : ∀ w : ℝ, 0 ≤ w → tangent w z (d+N) ≤ 720*y) :
    (z^5-4*z^5*N/m)/720 ≤ m^4*y := by
  have ht : tangent (z/m) z (m+N) ≤ 720*y := by
    refine le_trans ?_ (h (z/m) (div_nonneg hz hm.le))
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add_left hd N)
      (mul_nonneg (by norm_num) (pow_nonneg (div_nonneg hz hm.le) 5))) _
  have he : z^5-4*z^5*N/m = m^4 * tangent (z/m) z (m+N) := by
    unfold tangent
    field_simp
    ring
  rw [he,div_le_iff₀ (by norm_num : (0:ℝ)<720)]
  exact le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) (le_of_eq (by ring))

theorem inner_pos (p : Parameters) (hc : IsCompact K) (hk : K ⊆ curved T) :
    0 ≤ (∫ x in K, Mesh.weight p T x) :=
  setIntegral_nonneg hc.measurableSet (fun _ hx => (weight_regular p (hk hx).1).1)

theorem PieceSequence.scaled_inner (s : PieceSequence p T U Hs D)
    (hm : Tendsto M atTop atTop) (hd : ∀ᶠ n in atTop, (D n).card ≤ M n)
    (hc : IsCompact K) (hk : K ⊆ curved T) (ha : α ∈ Ioo (0:ℝ) 1)
    (hb : B < (α * ∫ x in K, Mesh.weight p T x)^5/720) :
    ∀ᶠ n in atTop, B < scale p M U Hs n := by
  let z := α * ∫ x in K, Mesh.weight p T x
  have hz : 0 ≤ z := mul_nonneg ha.1.le (inner_pos p hc hk)
  obtain ⟨N,hN⟩ := s.compact_bound hc hk ha
  have h1 : Tendsto (fun n => (M n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have h2 : Tendsto (fun n => (z^5-4*z^5*N/(M n:ℝ))/720) atTop (𝓝 (z^5/720)) := by
    simpa using ((tendsto_const_nhds (x := z^5)).sub
      ((tendsto_const_nhds (x := 4*z^5*N)).div_atTop h1)).div_const (720:ℝ)
  filter_upwards [hN,h1.eventually (eventually_gt_atTop 0),hd,
    h2.eventually (lt_mem_nhds hb)] with n hn hn' hnd hnb
  have h3 : ((D n).card:ℝ) ≤ M n := by exact_mod_cast hnd
  exact lt_of_lt_of_le hnb (tangent_scaled hn' h3 hz hn)

theorem PieceSequence.scaled_compact (s : PieceSequence p T U Hs D)
    (hm : Tendsto M atTop atTop) (hd : ∀ᶠ n in atTop, (D n).card ≤ M n)
    (hc : IsCompact K) (hk : K ⊆ curved T)
    (hb : B < (∫ x in K, Mesh.weight p T x)^5/720) :
    ∀ᶠ n in atTop, B < scale p M U Hs n := by
  let z := ∫ x in K, Mesh.weight p T x
  have h1 : Tendsto (fun α : ℝ => (α*z)^5/720) (𝓝[<] 1) (𝓝 (z^5/720)) := by
    have h0 : Continuous (fun α : ℝ => (α*z)^5/720) := by fun_prop
    simpa using (h0.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
  obtain ⟨α,hα,ha⟩ := ((h1.eventually (lt_mem_nhds hb)).and
    (show ∀ᶠ α : ℝ in 𝓝[<] 1, α ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsLT zero_lt_one)).exists
  exact s.scaled_inner hm hd hc hk ha hα

end Wits.Gaussian.V14

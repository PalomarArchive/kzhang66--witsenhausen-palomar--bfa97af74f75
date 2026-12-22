/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineCompact

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}

theorem extra_total (p : Parameters) (s : Bits) (A : Finset ℝ) (ht : 0 ≤ t)
    {w : ℝ → ℝ} (hw : ∀ v, 0 < w v) :
    Integrable (fun x => ∑ v ∈ A, extra p s t v (w v) x) ∧
    (∫ x, ∑ v ∈ A, extra p s t v (w v) x) = A.card*(p.k^2*(4/3)*t^3) := by
  have hi (v : ℝ) (_ : v ∈ A) : Integrable (extra p s t v (w v)) :=
    (Resolution.cap_area (div_nonneg ht (hw v).le) (state p s v)).1.const_mul _
  refine ⟨integrable_finsetSum A hi,?_⟩
  rw [integral_finsetSum A hi,←nsmul_eq_mul,←Finset.sum_const]
  apply Finset.sum_congr rfl
  intro v _
  have hp := hw v
  unfold extra
  rw [integral_const_mul,(Resolution.cap_area (div_nonneg ht hp.le) _).2]
  field_simp

theorem mass_int_on (p : Parameters) (hc : IsCompact K) (hk : K ⊆ clear T) :
    IntegrableOn (mass p T) K :=
  ContinuousOn.integrableOn_compact hc fun _ hx => (mass_cont p (hk hx)).continuousWithinAt

theorem gap_estimate (hS : Admissible p.source S h)
    (he : p.d s = p.fit S ∨ p.d s = h) :
    Integrable (fun x => dens p x*p.gap s x (S x)) ∧
    (∀ x, 0 ≤ dens p x*p.gap s x (S x)) ∧
    (∫ x, dens p x*p.gap s x (S x)) ≤ p.cost S h-p.optimum := by
  have hd : Admissible p.source S (p.d s) ∧ p.cost S (p.d s) ≤ p.cost S h := by
    rcases he with e|e
    · rw [e]
      exact ⟨fitted_admissible p.source_moment.1 hS,refit p.source_moment.1 hS _⟩
    rw [e]
    exact ⟨hS,le_rfl⟩
  have hj := (p.decoded s).1
  have hi : Integrable (fun x => p.gap s x (S x)) p.source :=
    (row_int hd.1 _).sub (row_int hj _)
  obtain ⟨hi',he'⟩ := Gain.to_density hi
  refine ⟨hi',fun x => mul_nonneg (d_pos ..).le (p.gap_nonneg ..),?_⟩
  rw [he']
  apply le_trans _ (sub_le_sub hd.2 (p.decoded s).2.2)
  rw [cost,J_row hd.1,J_row hj,← integral_sub (row_int hd.1 _) (row_int hj _)]
  exact le_rfl

theorem compact_floor (ht : p.T r ∈ p.canonical) (hc : IsCompact K)
    (hk : K ⊆ clear (p.T r)) (ha : α < 1) :
    ∀ᶠ y : Bits × ℝ in 𝓝 (r,0), ∀ S h, Admissible p.source S h →
    (p.d y.1 = p.fit S ∨ p.d y.1 = h) → 0 ≤ y.2 → ∀ N, levels N S →
    p.k^2*y.2^2*(α*(∫ x in K, mass p (p.T r) x)) ≤
      p.cost S h-p.optimum+N*(p.k^2*(4/3)*y.2^3) := by
  filter_upwards [cover_uniform ht hc hk ha] with y hy
  intro S h hS he ht0 N hl
  obtain ⟨A,hA,hS'⟩ := hl
  choose w hw hw' using hy
  obtain ⟨hi,he'⟩ := extra_total p y.1 A ht0 hw
  obtain ⟨hj,hn,hg⟩ := gap_estimate hS he
  have hn' (x) : 0 ≤ ∑ v ∈ A, extra p y.1 y.2 v (w v) x :=
    Finset.sum_nonneg fun v _ => extra_nn _ _ _ _ _ (hw v)
  have h1 : (∫ x in K, weightCut p r α y.2 x) ≤
      ∫ x, dens p x*p.gap y.1 x (S x) + ∑ v ∈ A, extra p y.1 y.2 v (w v) x := by
    apply le_trans _ (setIntegral_le_integral (s := K) (hj.add hi)
      (.of_forall fun x => add_nonneg (hn x) (hn' x)))
    apply setIntegral_mono_on (((mass_int_on p hc hk).const_mul α).const_mul _)
      (hj.add hi).integrableOn hc.measurableSet
    intro x hx
    apply (hw' (S x) x hx).trans
    exact add_le_add_right (Finset.single_le_sum
      (f := fun v => extra p y.1 y.2 v (w v) x)
      (fun v _ => extra_nn _ _ _ _ _ (hw v)) (hS' x)) _
  simp only [weightCut,integral_const_mul] at h1
  rw [integral_add hj hi,he'] at h1
  exact h1.trans (add_le_add hg (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)))

end Wits.Gaussian.Fine

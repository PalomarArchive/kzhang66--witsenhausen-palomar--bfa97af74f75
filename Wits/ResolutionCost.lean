/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionCentroid
public import Wits.GainUpper

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

variable {p : Parameters} {N : ℕ} {T U h : ℝ → ℝ}
def scaled (p : Parameters) (T : ℝ → ℝ) (x : ℝ) := T (p.σ*x)
def loss (p : Parameters) (T U : ℝ → ℝ) (z : ℝ) :=
  (Remote.score p U (p.fit T) (p.σ*z)-Remote.score p T (p.fit T) (p.σ*z))/(2*p.k^2*p.σ)
theorem scaled_cost (ha : Admissible p.source U h) :
    Integrable (fun z => Remote.score p U h (p.σ*z)) noise ∧
    (∫ z, Remote.score p U h (p.σ*z) ∂noise) = p.cost U h := by
  have hi : Integrable (Remote.score p U h) p.source := row_int ha _
  have hm : Measurable (fun z : ℝ => p.σ*z) := measurable_const.mul measurable_id
  rw [Parameters.cost,J_row ha,←TableBound.rescaled p]
  rw [←TableBound.rescaled p] at hi
  exact ⟨hi.comp_measurable hm,(integral_map hm.aemeasurable hi.aestronglyMeasurable).symm⟩

theorem loss_formula (ht : T ∈ p.canonical) (ha : Admissible p.source U (p.fit T)) :
    Integrable (loss p T U) noise ∧
    (∫ x, loss p T U x ∂noise) = (p.cost U (p.fit T)-p.optimum)/(2*p.k^2*p.σ) := by
  obtain ⟨h1,he⟩ := scaled_cost ha
  obtain ⟨h2,hf⟩ := scaled_cost ht.1
  refine ⟨(h1.sub h2).div_const _,?_⟩
  unfold loss
  rw [integral_div,integral_sub h1 h2,he,hf,ht.2.1]

theorem loss_bound (ht : T ∈ p.canonical) {x c : ℝ} (he : U (p.σ*x) = T (p.σ*c)) :
    loss p T U x ≤ (x-c)*(scaled p T x-scaled p T c) := by
  have hh := (Remote.canonical_policy ht).opt (p.σ*c) (T (p.σ*x))
  have := p.hs
  have := p.Kpos
  unfold loss
  rw [div_le_iff₀ (by positivity)]
  unfold Remote.score scaled row
  rw [he]
  unfold row at hh
  linarith only [hh]

def policy (p : Parameters) (N : ℕ) (u : ℕ → ℝ) (x : ℝ) := u (rank N (x/p.σ))
theorem policy_read (p : Parameters) (N : ℕ) (u : ℕ → ℝ) (x : ℝ) :
    policy p N u (p.σ*x) = u (rank N x) := by rw [policy,mul_div_cancel_left₀ _ p.hs.ne']

theorem policy_mono {u : ℕ → ℝ} (ho : ∀ i j, i ≤ j → j < N → u i ≤ u j)
    (p : Parameters) (hn : 0 < N) : Monotone (policy p N u) :=
  fun _ _ h => ho _ _ (ranked N (div_le_div_of_nonneg_right h p.hs.le)) (rank_lt hn _)

theorem policy_levels (p : Parameters) (u : ℕ → ℝ) (hn : 0 < N) :
    levels N (policy p N u) :=
  ⟨(Finset.range N).image u,Finset.card_image_le.trans (Finset.card_range _).le,
    fun _ => Finset.mem_image_of_mem _ (Finset.mem_range.mpr (rank_lt hn _))⟩

theorem admissible_levels (ht : T ∈ p.canonical) (hm : Monotone U) (hu : levels N U) :
    Admissible p.source U (p.fit T) := by
  obtain ⟨A,_,ha⟩ := hu
  obtain ⟨B,hB⟩ := (A.finite_toSet.image (fun x : ℝ => |x|)).bddAbove
  have hb (x) : |U x| ≤ B := hB (mem_image_of_mem _ (ha x))
  have hs := p.hs
  apply p.growth_admissible hm.measurable ht.1.recv (by positivity : 0 ≤ |B|+2*p.σ)
  · intro x;linarith [hb x,abs_nonneg x,le_abs_self B]
  intro y;linarith [(Remote.canonical_policy ht).recv y,abs_nonneg B]

end Wits.Gaussian.Resolution

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteRepresent
public import Wits.V13FiniteQuadratic

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

open Classical in
def W (P : Set ℝ) (c x : ℝ) :=
  if P.Nonempty then min ((infDist x P)^2) c else c

def C (k ℓ : ℝ) := 1+4*k/TableBound.Q (ℓ/2)
def level (h : ℝ → ℝ) (k A : ℝ) := {u | R h u ≤ k*A}

theorem cap_upper (P : Set ℝ) (x c : ℝ) : W P c x ≤ c := by
  unfold W
  split
  · exact min_le_right _ _
  exact le_rfl

theorem cap_member (hv : v ∈ P) (x c : ℝ) : W P c x ≤ (x-v)^2 := by
  unfold W
  rw [if_pos (show P.Nonempty from ⟨v,hv⟩)]
  apply (min_le_left _ _).trans
  have hh : infDist x P ≤ |x-v| := by rw [← Real.dist_eq]; exact infDist_le_dist_of_mem hv
  exact (pow_le_pow_left₀ infDist_nonneg hh 2).trans_eq (sq_abs _)

theorem cap_int (P : Set ℝ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hc : 0 ≤ c) : Integrable (W P c) μ := by
  have hm : Continuous (W P c) := by
    unfold W
    by_cases he : P.Nonempty
    · simp only [if_pos he]
      exact ((continuous_infDist_pt P).pow 2).min continuous_const
    simp only [if_neg he]
    exact continuous_const
  apply (integrable_const c).mono' hm.aestronglyMeasurable
  filter_upwards with x
  have hn : 0 ≤ W P c x := by
    unfold W
    split
    · exact le_min (sq_nonneg _) hc
    exact hc
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact cap_upper _ _ _

theorem fee_one (hk : 0 < k) (hl : 0 < ℓ) : 1 ≤ C k ℓ :=
  le_add_of_nonneg_right (div_nonneg (by positivity) (qpositive _ hl).le)

theorem slack (H : Criteria h k ℓ d A P) (hc : c ≤ A/2)
    (hu : R h u ≤ k*A → u ∈ P) (x : ℝ) :
    W (reps h P ℓ) c x ≤ C k ℓ*((x-u)^2+R h u/(2*k)) := by
  have hk := H.pk
  by_cases he : R h u ≤ k*A
  · apply (cap_member (show rep h P ℓ u ∈ reps h P ℓ from ⟨u,hu he,rfl⟩) x c).trans
    exact absorb (qpositive _ H.hp) hk (rep_square H (hu he)) x
  have hn : 0 ≤ R h u := integral_nonneg fun z => sq_nonneg _
  have hv : A/2 ≤ R h u/(2*k) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact (cap_upper _ _ _).trans (hc.trans (hv.trans
    ((le_add_of_nonneg_left (sq_nonneg (x-u))).trans
      (le_mul_of_one_le_left (by positivity) (fee_one hk H.hp)))))

theorem at_level (ha : Admissible p.source T h)
    (hl : 0 < ℓ) (hd : 2*ℓ < d) (hs : 2*p.k^2*A < ℓ^2*TableBound.Q (d/2)) :
    Criteria (p.fit T) (p.k^2) ℓ d A (level (p.fit T) (p.k^2) A) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ha.sig.aemeasurable).mpr inferInstance
  have hr : Continuous (R (p.fit T)) := posterior_risk_cont (signal_moment p.source_moment.1 ha).2.1
  obtain ⟨hm,hf⟩ := Wide.finite ha
  exact ⟨hm,hf,hr,p.Kpos,hl,hd,hs,isClosed_le hr continuous_const,fun _ hv => hv⟩
end Wits.Gaussian.V13.Fin

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpSingle

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}
open Central
variable {i : Bool} {c : jumps T} {C : Finset (jumps T)} {r e b : ℝ}

def wtQ (p : Parameters) (T : ℝ → ℝ) (i : Bool) (c : jumps T) :=
  dens p c.1 * amp2 p T i c / width c
def priceQ (p : Parameters) (T : ℝ → ℝ) (i : Bool) (c : jumps T) :=
  dens p c.1 * (amp2 p T i c)^2 / width c
def radQ (p : Parameters) (T : ℝ → ℝ) (i : Bool) (r : ℝ) (c : jumps T) :=
  r*wtQ p T i c

theorem width_pos (c : jumps T) : 0 < width c := sub_pos.mpr c.2
theorem wt_nn (p : Parameters) (i : Bool) (c : jumps T) : 0 ≤ wtQ p T i c :=
  div_nonneg (mul_nonneg (gaussianPDFReal_nonneg ..) (dist_min ..)) (width_pos c).le
theorem price_nn (p : Parameters) (i : Bool) (c : jumps T) : 0 ≤ priceQ p T i c :=
  div_nonneg (mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)) (width_pos c).le
theorem price_id (p : Parameters) (i : Bool) (c : jumps T) :
    priceQ p T i c = amp2 p T i c * wtQ p T i c := by unfold priceQ wtQ;ring

theorem rad_small (p : Parameters) (i : Bool) (c : jumps T) :
    Tendsto (fun r => radQ p T i r c) (𝓝[>] 0) (𝓝[≥] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hsimpa := (tendsto_id.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).mul_const (wtQ p T i c)
    simp only [zero_mul] at hsimpa
    exact hsimpa
  filter_upwards [eventually_mem_nhdsWithin] with r hr using mul_nonneg
    (show 0 ≤ r from (show 0 < r from hr).le) (wt_nn p i c)

theorem rad_legal (p : Parameters) (i : Bool) (C : Finset (jumps T)) :
    ∀ᶠ r in 𝓝[>] 0, ∀ c ∈ C, legal (posQ p c) (radQ p T i r c) := by
  rw [eventually_all_finset]
  exact fun c _ => (rad_small p i c).eventually (legal_eventually (rank_mem p c.1))

theorem part_bounds {s r y : ℝ} (hy : y ∈ partB s r) (hr : 0 ≤ r) :
    s-r ≤ y ∧ y < s+r := by
  rcases hy with hy|hy <;> constructor <;> linarith [hy.1,hy.2]

theorem rad_separate (p : Parameters) (i : Bool) (C : Finset (jumps T)) :
    ∀ᶠ r in 𝓝[>] 0, separate C (posQ p) (radQ p T i r) := by
  have h (c d : jumps T) (hcd : c.1 < d.1) :
      ∀ᶠ r in 𝓝[>] 0, Disjoint (partB (posQ p c) (radQ p T i r c))
        (partB (posQ p d) (radQ p T i r d)) := by
    have hl := tendsto_nhdsWithin_iff.mp (rad_small p i c)
    have hr := tendsto_nhdsWithin_iff.mp (rad_small p i d)
    have hh := (hl.1.const_add (posQ p c)).eventually_lt (hr.1.const_sub (posQ p d))
      (by simpa [posQ] using rank_strict p hcd)
    filter_upwards [hl.2,hr.2,hh] with r h1 h2 h3
    exact disjoint_left.mpr fun y hy hz =>
      (not_le.mpr ((part_bounds hy h1).2.trans h3)) (part_bounds hz h2).1
  unfold separate
  rw [eventually_all_finset]
  intro c _
  rw [eventually_all_finset]
  intro d _
  rcases lt_trichotomy c.1 d.1 with e|e|e
  · exact (h c d e).mono fun _ hr _ => hr
  · exact .of_forall fun _ hne => False.elim (hne (Subtype.ext e))
  exact (h d c e).mono fun _ hr _ => hr.symm

end Wits.Gaussian.Sharp

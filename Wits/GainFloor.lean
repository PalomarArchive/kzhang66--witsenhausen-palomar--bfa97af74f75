/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.GainDebit
public import Wits.RemoteIrregular

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Gain
open Parameters
set_option maxHeartbeats 2600000
open Central
variable {p : Parameters} {S h : ℝ → ℝ} {L : ℝ}

def costs (p : Parameters) (L : ℝ) : Set ℝ :=
  {c | ∃ S h, Admissible p.source S h ∧ gain L S ∧ p.cost S h = c}
def best (p : Parameters) (L : ℝ) := sInf (costs p L)

theorem populated (p : Parameters) (hL : 0 ≤ L) : (costs p L).Nonempty := by
  have ha : Admissible p.source id (fun _ => 0) := by
    refine ⟨measurable_id,measurable_const,?_,?_⟩
    · simp
    · unfold Gaussian.squareErr;simpa using (Remote.lift_int p.source_moment.1)
  exact ⟨_,id,fun _ => 0,ha,fun x y => by simpa using mul_nonneg hL (abs_nonneg (x-y)),rfl⟩

theorem unconditional_gap (hk : p.k ≤ 0.21) (hs : 4.99 ≤ p.σ) (hL : 0 ≤ L) :
    p.optimum < best p L := by
  obtain ⟨δ,hd,he⟩ := Remote.positive_gain_gap hk hs L
  refine (lt_add_of_pos_right _ hd).trans_le (le_csInf (populated p hL) ?_)
  rintro _ ⟨S,h,ha,hg,rfl⟩
  exact he S h ha hg

theorem quantitative_floor (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) (hL : 0 ≤ L) :
    min (0.17-p.optimum) (0.017/(1+L)) ≤ best p L-p.optimum := by
  apply le_sub_iff_add_le.mpr
  apply le_csInf (populated p hL)
  rintro _ ⟨S,h,ha,hl,rfl⟩
  apply le_trans _ (show p.cost S (p.fit S) ≤ p.cost S h from refit p.source_moment.1 ha _)
  apply le_sub_iff_add_le.mp
  rcases le_total (p.cost S (p.fit S)) 0.17 with hu|hu
  · apply le_trans (min_le_right _ _)
    rw [div_le_iff₀ (by positivity)]
    linarith only [small_cost_gain ha hk hk' hs hs' hL hl hu]
  exact le_trans (min_le_left _ _) (sub_le_sub hu le_rfl)

theorem eq_gainfinite (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002) (hL : 0 ≤ L)
    (hu : p.optimum ≤ 0.168) :
    min 0.002 (0.017/(1+L)) ≤ best p L-p.optimum :=
  (min_le_min (show 0.002 ≤ 0.17-p.optimum by linarith) le_rfl).trans
    (quantitative_floor hk hk' hs hs' hL)

end Wits.Gaussian.Gain

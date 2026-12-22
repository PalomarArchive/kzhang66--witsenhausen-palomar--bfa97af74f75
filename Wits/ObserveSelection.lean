/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ObserveCandidates

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

namespace Wits.Gaussian.Observe
open Parameters Transfer Stability
set_option maxHeartbeats 2300000

open Search
variable {s : Sizes} {p : Parameters} {T h : ℝ → ℝ} {w : p.Plan}
def matched (s : Sizes) (q : ℕ) (A B : ℚ → ℚ) :=
  ∀ y ∈ points s q, |A y-B y| ≤ tolerance s q/2
instance (s : Sizes) (q : ℕ) (A B : ℚ → ℚ) : Decidable (matched s q A B) := by
  unfold matched;infer_instance
def filterList {α : Type} (s : Sizes) (q : ℕ) (A : α → ℚ → ℚ) (B : ℚ → ℚ) (l : Finset α) :=
  l.filter fun v => matched s q (A v) B

def accurate (p : Parameters) (s : Sizes) (q : ℕ) (S : ℝ → ℝ) (A : ℚ → ℚ) :=
  ∀ y ∈ points s q, |(A y:ℝ)-p.obs S y| ≤ (tolerance s q:ℝ)/8

theorem criterion {q : ℕ} {A B : ℚ → ℚ} :
    matched s q A B ↔ ∀ y ∈ points s q, |(A y:ℝ)-(B y:ℝ)| ≤ (tolerance s q:ℝ)/2 := by
  unfold matched
  constructor <;> intro hc y hy <;> exact_mod_cast hc y hy

theorem select_from_cover (a : w.Output) (hg : Good p s) (q n : ℕ)
    (hn : cover_bits s q ≤ n+1) (hc : a.covers (cover_bits s q) n)
    (ht : Admissible p.source T h) (ho : p.cost T h = p.optimum)
    (A : Machine.Word (a.e.width n) → ℚ → ℚ) (B : ℚ → ℚ)
    (ha : ∀ v ∈ Machine.survivors n (a.scores n),
      accurate p s q (a.S n (Machine.bits v)) (A v))
    (hb : accurate p s q T B) :
    let kept := filterList s q A B (Machine.survivors n (a.scores n))
    kept.Nonempty ∧ ∀ v ∈ kept, p.act (a.S n (Machine.bits v)) (a.h n (Machine.bits v))
      T h ≤ (1/2:ℝ)^q := by
  intro kept
  constructor
  · obtain ⟨v,hv,_,_,hadm,_,hδ⟩ := hc T h ht ho
    refine ⟨v,Finset.mem_filter.mpr ⟨hv,criterion.mpr ?_⟩⟩
    intro y hy
    apply (measured (ha v hv y hy) (hb y hy)).1
    apply le_trans (obs_dist hadm ht y)
    exact (le_max_left _ _).trans (hδ.le.trans (density_target s q))
  intro v hv
  obtain ⟨hv',he⟩ := Finset.mem_filter.mp hv
  obtain ⟨had,hc'⟩ := candidate a hv'
  apply precision hg q had ht ho (hc'.trans (cost_target hn))
  exact fun y hy => (measured (ha v hv' y hy) (hb y hy)).2 (criterion.mp he y hy)

theorem oracle_ready {u : Oracle.Plant} (h : Oracle.Matches u p) (q : ℕ) :
    let b := cover_bits (controls u) q
    b ≤ Oracle.stage u b+1 ∧ (Oracle.output h).covers b (Oracle.stage u b) := by
  intro b
  have hb : 1 ≤ b := by unfold b cover_bits;omega
  obtain ⟨_,hw⟩ := Oracle.stage_linear u
  exact ⟨(hw b hb).1,Oracle.coverage h b⟩

end Wits.Gaussian.Observe

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OracleEvaluation

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Oracle
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

variable {p : Parameters} {a : Plant}
def tableCost (a : Plant) (q m : ℕ) (s : Bits) :=
  evalQ a q m (obsCount (size a.s) q m) (stateCount m) (100*m^2) (entries a q m s) s
def pickFirst (a : Plant) (q m : ℕ) (s : Bits) :=
  move a q m (obsCount (size a.s) q m) (stateCount m) (entries a q m s)
def readFirst (a : Plant) (q m : ℕ) (s : Bits) :=
  writeQ (mark a m (100*m^2) (stateCount m) s)
    (rationalState m (stateCount m) (pickFirst a q m s)) (100*m^2)
def readSecond (a : Plant) (q m : ℕ) (s : Bits) :=
  rationalRead m (obsCount (size a.s) q m) (entries a q m s)
noncomputable def sent (a : Plant) (q m : ℕ) (s : Bits) :=
  patch a m (gridN m) (stateCount m) s (stateRead m (stateCount m) (pickFirst a q m s))

theorem read_first (a : Plant) (q m : ℕ) (s : Bits) (x : ℚ) :
    (readFirst a q m s x:ℝ) = sent a q m s x :=
  writeQ_eq _ _ _ (state_ok _ _ _) _ _

theorem verified_grid (h : Matches a p) {q m : ℕ} (hc : p.orderedModel.Checks q m) {r s : Bits}
    (hrs : rank r (2*(gridN m)^2) = rank s (2*(gridN m)^2)) :
    p.orderedModel.Evaluation q m r (tableCost a q m s) (sent a q m s) (received a q m s) :=
  evaluate h hc (state_mesh _ hc) (Nat.le_add_right _ _) (entries a q m s) hrs (obs_ok h.ordered hc hrs)

def scores (a : Plant) (q : ℕ) (v : Machine.Word (width a q)) : ℚ :=
  tableCost a q (rad a q) (Machine.bits v)
def choose (a : Plant) := Machine.run (scores a)
def first (a : Plant) (q : ℕ) := readFirst a q (rad a q) (choose a (q+1))
def second (a : Plant) (q : ℕ) := readSecond a q (rad a q) (choose a (q+1))
def lo (a : Plant) (q : ℕ) := Machine.lower q (scores a q)
def hi (a : Plant) (q : ℕ) := Machine.upper q (scores a q)
def keep (a : Plant) (q : ℕ) := Machine.survivors q (scores a q)

noncomputable def output (h : Matches a p) : (plan h.ordered).Output := by
  let w := plan h.ordered
  have hg (q) (r) := verified_grid h (w.cutoff_checks q) (w.extension q r)
  let e : Data := ⟨w.width,w.width_growing,fun q r => (tableCost a q (w.m q) r:ℝ),
    p.orderedModel.F,fun q r => (hg q r).score.trans (by unfold tau;linarith [eta_pos q])⟩
  exact ⟨e,(fun q => sent a q (w.m q)),(fun q => received a q (w.m q)),
    rfl,rfl,fun _ _ => ⟨_,rfl⟩,fun q r =>
      (verified_grid h (w.cutoff_checks q) (r := r) (s := r) rfl).finite,
    fun q r => ⟨_,rfl,hg q r⟩⟩

theorem program_scores (h : Matches a p) : (output h).scores = scores a := by
  funext q v
  apply Rat.cast_injective (α := ℝ)
  exact (output h).rational_input q v

theorem laws (h : Matches a p) (q : ℕ) (x y : ℚ) :
    (first a q x:ℝ) = (output h).U q x ∧ (second a q y:ℝ) = (output h).d q y := by
  have he : choose a (q+1) = (output h).e.seq (q+1) := by
    have ht := ((output h).selected_prefix q).2.1
    rw [program_scores] at ht
    exact ht
  unfold first second
  rw [he]
  exact ⟨read_first _ _ _ _ _,read_ok _ _ _ _⟩

theorem construction (h : Matches a p) :
    ∃ r, Tendsto (choose a) atTop (𝓝 r) ∧
      (∀ s, p.orderedModel.F s = p.optimum → Before r s) ∧
      p.Guarantees (output h).U (output h).d (lo a) (hi a)
        (p.orderedModel.T r) (p.orderedModel.d r) := by
  have ht := p.plan_guarantees (output h)
  rw [program_scores] at ht
  exact ht

theorem all_pairs (h : Matches a p) (T d : ℝ → ℝ) (ha : Admissible p.source T d) :
    p.cost T d = p.optimum ↔
      ∃ r, same p.source T d (p.orderedModel.T r) (p.orderedModel.d r) ∧
       ∀ q, Machine.take (width a q) r ∈ keep a q := by
  have he := (output h).finite_iff T d ha
  rw [program_scores] at he
  exact he

end Wits.Gaussian.Oracle

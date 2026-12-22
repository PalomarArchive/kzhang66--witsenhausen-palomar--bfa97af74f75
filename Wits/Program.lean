/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CutoffProgram

@[expose] public section
/- Finite searches with rational parameters. The executable definitions
   do not take a score oracle or an unproved certificate. -/
open Set Filter Topology
namespace Wits.Gaussian.Quad
open Search Grid Cutoff Parameters
set_option maxHeartbeats 1850000
def inputs (k : ℚ) {σ : ℚ} (hp : 0 < σ) (q : ℕ) (v : Machine.Word (widthQ k hp q)) : ℚ :=
  gridScore k σ q (cutoffQ k hp q) (Machine.bits v)
def selectQ (k : ℚ) {σ : ℚ} (hp : 0 < σ) := Machine.run (inputs k hp)
def firstLaw (k : ℚ) {σ : ℚ} (hp : 0 < σ) (q : ℕ) :=
  gridFirst k σ q (cutoffQ k hp q) (selectQ k hp (q+1))
def secondLaw (k : ℚ) {σ : ℚ} (hp : 0 < σ) (q : ℕ) :=
  gridSecond σ q (cutoffQ k hp q) (selectQ k hp (q+1))
def lowerQ (k : ℚ) {σ : ℚ} (hp : 0 < σ) (q : ℕ) := Machine.lower q (inputs k hp q)
def upperQ (k : ℚ) {σ : ℚ} (hp : 0 < σ) (q : ℕ) := Machine.upper q (inputs k hp q)
def listQ (k : ℚ) {σ : ℚ} (hp : 0 < σ) (q : ℕ) := Machine.survivors q (inputs k hp q)

variable (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k) (hs : (σ:ℝ) = p.σ)
noncomputable def buildTables (w : p.orderedModel.Plan) (hk : (k:ℝ) = p.k)
    (hs : (σ:ℝ) = p.σ) : w.Output := by
  have hg (q) (r) := complete_grid p hk hs (w.cutoff_checks q) (w.extension q r)
  let e : Data := ⟨w.width,w.width_growing,fun q r => (gridScore k σ q (w.m q) r:ℝ),
    p.orderedModel.F,fun q r => (hg q r).score.trans (by unfold tau;linarith [eta_pos q])⟩
  exact ⟨e,(fun q => signalReal p k σ q (w.m q)),(fun q => receiveReal σ q (w.m q)),
    rfl,rfl,fun _ _ => ⟨_,rfl⟩,fun q r =>
      (complete_grid p hk hs (w.cutoff_checks q) (r := r) (s := r) rfl).finite,
    fun q r => ⟨_,rfl,hg q r⟩⟩

noncomputable def outputQ (hk : (k:ℝ) = p.k) (hs : (σ:ℝ) = p.σ) (hp : 0 < σ) :=
  buildTables p (schedule p hk hs hp) hk hs

theorem inputs_exact (hp : 0 < σ) : (outputQ p hk hs hp).scores = inputs k hp := by
  funext q v
  apply Rat.cast_injective (α := ℝ)
  exact (outputQ p hk hs hp).rational_input q v

theorem read_laws (hp : 0 < σ) (q : ℕ) (x y : ℚ) :
    (firstLaw k hp q x:ℝ) = (outputQ p hk hs hp).U q x ∧
    (secondLaw k hp q y:ℝ) = (outputQ p hk hs hp).d q y := by
  have hi : selectQ k hp (q+1) = (outputQ p hk hs hp).e.seq (q+1) := by
    have h := ((outputQ p hk hs hp).selected_prefix q).2.1
    rw [inputs_exact] at h
    exact h
  unfold firstLaw secondLaw
  rw [hi]
  exact read_grid p hk hs _ _ _ x y

theorem executable_construction (hp : 0 < σ) :
    ∃ r, Tendsto (selectQ k hp) atTop (𝓝 r) ∧
      (∀ s, p.orderedModel.F s = p.optimum → Before r s) ∧
      p.Guarantees (outputQ p hk hs hp).U (outputQ p hk hs hp).d
        (lowerQ k hp) (upperQ k hp) (p.orderedModel.T r) (p.orderedModel.d r) := by
  have h := p.plan_guarantees (outputQ p hk hs hp)
  rw [inputs_exact] at h
  exact h

include hk hs in
theorem corollary_4_4_rational (hp : 0 < σ) (T h : ℝ → ℝ) (ha : Admissible p.source T h) :
    p.cost T h = p.optimum ↔
      ∃ r, same p.source T h (p.orderedModel.T r) (p.orderedModel.d r) ∧
       ∀ q, Machine.take (widthQ k hp q) r ∈ listQ k hp q := by
  have he := (outputQ p hk hs hp).finite_iff T h ha
  rw [inputs_exact] at he
  exact he
end Wits.Gaussian.Quad

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RadiusCap
public import Wits.RationalDecay

@[expose] public section
/- Executable doubling on a rational sufficient condition. The initial
   integer, each comparison, and the first passing index use no real data.
   q = 0 is stage 1 of the article. -/
namespace Wits.Gaussian.Quad
open Search Cutoff Parameters
set_option maxHeartbeats 1350000
def initialQ (k σ : ℚ) := ⌈8*(1+(σ+1)+(2+2*(σ+1))/k)⌉₊+1

theorem initialQ_ok (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k) (hs : (σ:ℝ) = p.σ) :
    p.startOK (initialQ k σ) := by
  unfold startOK D
  rw [← hs,← hk]
  have h := lt_of_le_of_lt (Nat.le_ceil (8*(1+(σ+1)+(2+2*(σ+1))/k))) (lt_add_one _)
  unfold initialQ
  rw [← Rat.cast_lt (K := ℝ)] at h
  push_cast at h ⊢
  exact h

theorem stopQ_exists (k : ℚ) {σ : ℚ} (hs : 0 < σ) :
    ∃ L : ℕ, ∀ q : ℕ, ∃ i, passTest (fun _ => limitQ k σ) (initialQ k σ) q i ∧
      (∀ j < i, ¬ passTest (fun _ => limitQ k σ) (initialQ k σ) q j) ∧
      (candidate (initialQ k σ) i)^2 ≤ ((initialQ k σ)^2+4*L)*(q+1) := by
  obtain ⟨L,hL,h⟩ := (test_decay k hs).threshold
  refine ⟨L,stop_linear (by unfold initialQ;positivity) ?_⟩
  intro q m hm
  exact ⟨(Nat.le_mul_of_pos_left (q+1) hL).trans hm,by linarith [h q m hm,tau_pos q]⟩

theorem termination (k : ℚ) {σ : ℚ} (hs : 0 < σ) (q : ℕ) :
    ∃ i, passTest (fun _ => limitQ k σ) (initialQ k σ) q i := by
  obtain ⟨_,h⟩ := stopQ_exists k hs
  obtain ⟨i,hi,_⟩ := h q
  exact ⟨i,hi⟩

def stopQ (k : ℚ) {σ : ℚ} (hs : 0 < σ) (q : ℕ) : ℕ :=
  firstTest (fun _ => limitQ k σ) (initialQ k σ) q (termination k hs q)
def cutoffQ (k : ℚ) {σ : ℚ} (hs : 0 < σ) (q : ℕ) :=
  candidate (initialQ k σ) (stopQ k hs q)
def sizeQ (k : ℚ) {σ : ℚ} (hs : 0 < σ) :=
  padSizes (fun q => 100*(cutoffQ k hs q)^2)
def widthQ (k : ℚ) {σ : ℚ} (hs : 0 < σ) (q : ℕ) := 2*(sizeQ k hs q)^2

noncomputable def schedule (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k)
    (hs : (σ:ℝ) = p.σ) (hp : 0 < σ) : p.orderedModel.Plan where
  u := initialQ k σ
  z := fun _ => limitQ k σ
  start := initialQ_ok p.orderedModel hk hs
  bounds := fun _ m => limitQ_ok p.orderedModel hk hs m
  stop := stopQ k hp
  passed := fun q => Nat.find_spec (termination k hp q)
  first := fun q _ h => Nat.find_min (termination k hp q) h
  A := (initialQ k σ)^2+4*(stopQ_exists k hp).choose
  pos := by unfold initialQ;positivity
  linear := by
    intro q
    obtain ⟨i,hi,_,hl⟩ := (stopQ_exists k hp).choose_spec q
    have hj : stopQ k hp q ≤ i := Nat.find_min' (termination k hp q) hi
    apply le_trans _ hl
    unfold candidate
    gcongr

theorem schedule_correct (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k)
    (hs : (σ:ℝ) = p.σ) (hp : 0 < σ) :
    StrictMono (sizeQ k hp) ∧ (∀ q, p.orderedModel.Checks q (cutoffQ k hp q)) ∧
      ∃ C : ℕ, ∀ q, sizeQ k hp q ≤ C*(q+1) := by
  let w := schedule p hk hs hp
  exact ⟨w.growing,w.cutoff_checks,100*w.A,fun q => (w.dimensions q).2⟩
end Wits.Gaussian.Quad

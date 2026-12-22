/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OracleCutoff

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Oracle
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

variable {p : Parameters} {a : Plant}
theorem modulus_guard (h : Matches a p) (m : ℕ) :
    p.modulus m*m*(1/2:ℝ)^(gridN m) ≤ (hBudget (size a.k) (size a.s) m:ℝ)*decayQ (size a.s) m := by
  apply (mul_le_mul_of_nonneg_left (exp_grid _ m)
    (mul_nonneg (zero_le_one.trans (p.modulus_one m)) (Nat.cast_nonneg _))).trans
  apply mul_le_mul_of_nonneg_right _ (by rw [decayQ_cast];positivity)
  rw [modulus,H_polynomial]
  unfold hBudget
  push_cast
  obtain ⟨h3,h2,h1⟩ := abs_moments
  have h4 := hk h
  have h5 := hs h
  have := p.hk
  have := p.hs
  rw [h2,mul_one]
  gcongr

def start (a : Plant) := initialQ (base a.k a.hk) (size a.s)
def tests (a : Plant) := fun _ : ℕ => limitQ (size a.k) (size a.s)
theorem started (h : Matches a p) : p.startOK (start a) := by
  have hb := base_pos a.k a.hk
  have h1 : (0:ℝ) < base a.k a.hk := by exact_mod_cast hb
  have h2 := h.k.floor a.hk
  have h3 := hs h
  have h4 := p.hs
  have hu := h4.trans_le h3
  have hh := lt_of_le_of_lt (Nat.le_ceil
    (8*(1+(size a.s+1)+(2+2*(size a.s+1))/base a.k a.hk))) (lt_add_one _)
  rw [← Rat.cast_lt (K := ℝ)] at hh
  unfold startOK D start initialQ
  push_cast at hh ⊢
  apply lt_of_le_of_lt _ hh
  gcongr

theorem test_guard (h : Matches a p) (q m : ℕ) :
    p.cutoffTest m ≤ (tests a q m:ℝ) := by
  simp only [tests,limitQ,cutoffTest,Rat.cast_max,Rat.cast_mul,Rat.cast_ofNat]
  exact max_le_max ((cost_mono p.hs (hs h) m).trans (rBudget_ok (size_pos _) m))
    (max_le_max (modulus_guard h m) (max_le_max (omitted_ok _ m)
      (max_le_max (source_guard h m) (noise_guard h m))))

theorem terminating (a : Plant) :
    ∃ L : ℕ, ∀ q : ℕ, ∃ i, passTest (tests a) (start a) q i ∧
      (∀ j < i, ¬ passTest (tests a) (start a) q j) ∧
      (candidate (start a) i)^2 ≤ ((start a)^2+4*L)*(q+1) := by
  obtain ⟨L,hL,h⟩ := (test_decay (size a.k) (size_pos a.s)).threshold
  refine ⟨L,stop_linear (by unfold start initialQ;positivity) ?_⟩
  intro q m hm
  unfold tests
  exact ⟨(Nat.le_mul_of_pos_left (q+1) hL).trans hm,by linarith [h q m hm,tau_pos q]⟩

theorem halts (a : Plant) (q : ℕ) : ∃ i, passTest (tests a) (start a) q i := by
  obtain ⟨_,h⟩ := terminating a
  obtain ⟨i,hi,_⟩ := h q
  exact ⟨i,hi⟩

def step (a : Plant) (q : ℕ) := firstTest (tests a) (start a) q (halts a q)
def rad (a : Plant) (q : ℕ) := candidate (start a) (step a q)
def dims (a : Plant) := padSizes (fun q => 100*(rad a q)^2)
def width (a : Plant) (q : ℕ) := 2*(dims a q)^2

noncomputable def plan (h : Matches a p) : p.Plan where
  u := start a
  z := tests a
  start := started h
  bounds := test_guard h
  stop := step a
  passed := fun q => Nat.find_spec (halts a q)
  first := fun q _ h => Nat.find_min (halts a q) h
  A := (start a)^2+4*(terminating a).choose
  pos := by unfold start initialQ;positivity
  linear := by
    intro q
    obtain ⟨i,hi,_,hl⟩ := (terminating a).choose_spec q
    have hj : step a q ≤ i := Nat.find_min' (halts a q) hi
    apply le_trans _ hl
    unfold candidate
    gcongr

theorem plan_correct (h : Matches a p) :
    StrictMono (dims a) ∧ (∀ q, p.Checks q (rad a q)) ∧
      ∃ C : ℕ, ∀ q, dims a q ≤ C*(q+1) :=
  ⟨(plan h).growing,(plan h).cutoff_checks,100*(plan h).A,fun q => ((plan h).dimensions q).2⟩

theorem Matches.ordered (h : Matches a p) : Matches a p.orderedModel := ⟨h.k,h.s⟩

end Wits.Gaussian.Oracle

module

public import Bridge.Encoding
public import Wits.V14Theorem31

@[expose] public section

/-! Section 3.2. The program on rational numbers behind `construct`, and the relation of its
output to the finite searches of the library. -/

open MeasureTheory ProbabilityTheory Set Filter Topology

set_option autoImplicit false

namespace Witsenhausen.Bridge

open Wits.Gaussian Wits.Search

/-- The table of a receiver on `[-m, m]` with cells of length `1 / (n + 1)`. The right
endpoint takes the value of the last cell. -/
def receiverTable (m n : ℕ) (v : ℤ → ℚ) : Table where
  radius := m
  mesh := n + 1
  value := v
  changes := [((m : ℚ), v (Cutoff.edge m n - 1))]

/-- The table of a signal on `[-m/8, m/8]`, with the prescribed values `w j` at the first `N`
rational states. -/
def signalTable (m n : ℕ) (v : ℤ → ℚ) (N : ℕ) (w : ℕ → ℚ) : Table where
  radius := m / 8
  mesh := 8 * (n + 1)
  value := v
  changes := (List.range N).reverse.map (fun j => (Wits.RationalOrder.atIndex j, w j)) ++
    [((m / 8 : ℚ), v (Cutoff.edge m n - 1))]

/-- The finite searches for real parameters given by rational approximations. -/
def program (a : Oracle.Plant) : Witsenhausen.Search where
  size := Oracle.dims a
  state := Wits.RationalOrder.atIndex
  score n r := Oracle.tableCost a n (Oracle.rad a n) r
  signal n r :=
    let m := Oracle.rad a n
    signalTable m (Quad.stateCount m) (Oracle.pickFirst a n m r) (100 * m ^ 2)
      (Oracle.mark a m (100 * m ^ 2) (Quad.stateCount m) r)
  receiver n r :=
    let m := Oracle.rad a n
    receiverTable m (Quad.obsCount (Oracle.size a.s) n m) (Oracle.entries a n m r)
  selected := Oracle.choose a
  lower := Oracle.lo a
  upper := Oracle.hi a

theorem shifted {f : ℕ → ℚ} {x : ℝ} (h : Approximates f x) (n : ℕ) :
    |(f (n + 1) : ℝ) - x| ≤ (1 / 2 : ℝ) ^ n :=
  (h (n + 1) (Nat.succ_pos n)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n))

theorem safe_of {f : ℕ → ℚ} (h : ∃ x, 0 < x ∧ Approximates f x) :
    Oracle.safe (Oracle.fromDyadic fun n => f (n + 1)) := by
  obtain ⟨x, hx, hf⟩ := h
  exact (Oracle.readBits _ (shifted hf)).safe_of hx

/-- The value of `construct` in the solution. It is compiled as a program. -/
def construct (f g : ℕ → ℚ) (hf : ∃ k, 0 < k ∧ Approximates f k)
    (hg : ∃ σ, 0 < σ ∧ Approximates g σ) : Witsenhausen.Search :=
  program (Oracle.plant (fun n => f (n + 1)) (fun n => g (n + 1)) (safe_of hf) (safe_of hg))

noncomputable section

theorem receiverTable_law (m n : ℕ) (v : ℤ → ℚ) :
    (receiverTable m n v).law = Cutoff.table m n v := by
  funext y
  simp only [receiverTable, Table.law, List.foldr_cons, List.foldr_nil, Cutoff.table, Cutoff.cell,
    Wits.Grid.label, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
  by_cases h : y = m
  · subst h
    simp
  · simp only [if_neg h]

theorem signalTable_law (m n : ℕ) (v : ℤ → ℚ) (N : ℕ) (w : ℕ → ℚ) :
    (signalTable m n v N w).law = Wits.Grid.write Wits.RationalOrder.states w
      (Cutoff.stateRead m n v) N := by
  funext x
  have h0 : (if x = ((m / 8 : ℚ) : ℝ) then ((v (Cutoff.edge m n - 1) : ℚ) : ℝ) else
      if |x| ≤ ((m / 8 : ℚ) : ℝ) then (v ⌊x * ((8 * (n + 1) : ℕ) : ℝ)⌋ : ℝ) else 0) =
      Cutoff.stateRead m n v x := by
    unfold Cutoff.stateRead Cutoff.table Cutoff.cell Wits.Grid.label
    have e1 : x = ((m / 8 : ℚ) : ℝ) ↔ 8 * x = m := by
      push_cast
      constructor <;> intro h <;> linarith
    have e2 : |x| ≤ ((m / 8 : ℚ) : ℝ) ↔ |8 * x| ≤ m := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      push_cast
      constructor <;> intro h <;> linarith
    have e3 : x * ((8 * (n + 1) : ℕ) : ℝ) = 8 * x * ((n : ℝ) + 1) := by
      push_cast
      ring
    simp only [e1, e2, e3]
    by_cases h : 8 * x = m
    · simp [h]
    · simp only [if_neg h]
  unfold Table.law signalTable
  simp only [List.foldr_append, List.foldr_cons, List.foldr_nil]
  rw [h0]
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, List.reverse_append, List.map_append, List.foldr_append, ih]
    rfl

variable {p : Parameters} {a : Oracle.Plant} (m : Oracle.Matches a p)

theorem width_eq (n : ℕ) : (Oracle.output m).e.width n = 2 * (program a).size n ^ 2 := rfl

theorem description_eq (n : ℕ) (r : Stream) :
    (program a).description n r = trunc ((Oracle.output m).e.width n) r := rfl

theorem score_eq (n : ℕ) (r : Stream) :
    ((program a).score n r : ℝ) = (Oracle.output m).e.score n r := rfl

theorem signal_eq (n : ℕ) (r : Stream) :
    ((program a).signal n r).law = (Oracle.output m).S n r :=
  signalTable_law ..

theorem receiver_eq (n : ℕ) (r : Stream) :
    ((program a).receiver n r).law = (Oracle.output m).h n r :=
  receiverTable_law ..

theorem selected_eq : (program a).selected = (Oracle.output m).e.seq := by
  change Machine.run (Oracle.scores a) = _
  rw [← Oracle.program_scores m]
  exact funext (Machine.identical_selection (Oracle.output m).rational_input)

theorem signalLaw_eq (n : ℕ) : (program a).signalLaw n = (Oracle.output m).U n := by
  unfold Search.signalLaw
  rw [signal_eq m, selected_eq m]
  rfl

theorem receiverLaw_eq (n : ℕ) : (program a).receiverLaw n = (Oracle.output m).d n := by
  unfold Search.receiverLaw
  rw [receiver_eq m, selected_eq m]
  rfl

theorem passes_iff (n : ℕ) (r : Stream) :
    (program a).Passes n r ↔ (Oracle.output m).e.pass n r := by
  let e := (Oracle.output m).e
  have h (t : Stream) : ((program a).score n ((program a).description n r) ≤
      (program a).score n ((program a).description n t) + 3 * (1 / 2) ^ (n + 4)) ↔
      e.scoreAt n r ≤ e.scoreAt n t + 3 * η n := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    rfl
  unfold Search.Passes
  simp only [h]
  exact ⟨fun h => h (e.min_score n).choose, fun h t =>
    h.trans (add_le_add_left ((e.min_score n).choose_spec t) _)⟩

include m in
/-- The cutoffs of the finite searches tend to infinity. -/
theorem radius_tendsto : Tendsto (fun n => Oracle.rad a n) atTop atTop := by
  have h (n : ℕ) : n + 1 ≤ Oracle.rad a n ^ 2 := ((Oracle.plan m.ordered).passed n).1
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b ^ 2, fun n hn => ?_⟩
  by_contra hc
  have h1 : Oracle.rad a n ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have := h n
  omega

end

end Witsenhausen.Bridge

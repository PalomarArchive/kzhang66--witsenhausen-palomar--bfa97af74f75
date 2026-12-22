/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OracleReceiver
public import Wits.OracleLabels
public import Wits.OracleState
public import Wits.OracleMass

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Oracle
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

open RationalOrder
def fee (a : Plant) (q m l n N : ℕ) (v : ℤ → ℚ) (s : Bits) (j : ℕ) :=
  if selected m N j then
    let c := priceAt a q m l v (atIndex j) (mark a m N n s j)
    max (min 1 (c-rationalState m n (estimated a q m l n v) (atIndex j))) 0
  else 0
def fees (a : Plant) (q m l n N : ℕ) (v : ℤ → ℚ) (s : Bits) :=
  ∑ j ∈ Finset.range N, weightQ j * fee a q m l n N v s j
def evalQ (a : Plant) (q m l n N : ℕ) (v : ℤ → ℚ) (s : Bits) :=
  mean a m n (estimated a q m l n v) (tolerance q) + fees a q m l n N v s

theorem fees_nn (a : Plant) (q m l n N : ℕ) (v : ℤ → ℚ) (s : Bits) :
    0 ≤ (fees a q m l n N v s:ℝ) := by
  apply Rat.cast_nonneg.mpr
  refine Finset.sum_nonneg fun j _ => mul_nonneg (by unfold weightQ;positivity) ?_
  unfold fee
  split
  · exact le_max_right _ _
  exact le_rfl

variable {p : Parameters} {a : Plant}
theorem fees_ok (h : Matches a p) {q m l n : ℕ}
    (hc : p.orderedModel.Checks q m) (hn : p.orderedModel.modulus m * mesh n ≤ tau q)
    (hn' : m ≤ n) (v : ℤ → ℚ) {r s : Bits}
    (hrs : rank r (2*(gridN m)^2) = rank s (2*(gridN m)^2))
    (ho : Observation p.σ m (gridN m) (tau q) r (table m l v)) :
    |(fees a q m l n (gridN m) v s:ℝ) -
        ∑' j, p.orderedModel.family.tests.charge r j| ≤ 11*tau q := by
  obtain ⟨_,hl,_,hw⟩ := p.orderedModel.from_checks hc
  have ha := real_state h.ordered hc hn hn' v ho
  simp only [fees,Rat.cast_sum,Rat.cast_mul,weightQ_eq p]
  apply penalty_error _ r m (gridN m) (tau_pos q) hw
  · intro j hj hx
    have hu : p.orderedModel.includedAt m (gridN m) j := ⟨hj,hx⟩
    have hs' := (selected_iff p _ _ _).mpr hu
    let b := mark a m (gridN m) n s j
    have he := row_ok h q m l v (atIndex j) b
    have hd := price_est h hl hn hc.rounding hu hrs ho ha
      (priceAt a q m l v (atIndex j) b) he
    simp only [fee,if_pos hs',Rat.cast_max,Rat.cast_min,Rat.cast_sub,Rat.cast_one,
      Rat.cast_zero,state_ok]
    exact hd
  intro j _ hx
  have h : ¬ selected m (gridN m) j := fun hh =>
    not_le_of_gt hx (((selected_iff p _ _ _).mp hh).2)
  simp [fee,h]

theorem evaluate (h : Matches a p) {q m l n : ℕ}
    (hc : p.orderedModel.Checks q m) (hn : p.orderedModel.modulus m * mesh n ≤ tau q)
    (hn' : m ≤ n) (v : ℤ → ℚ) {r s : Bits}
    (hrs : rank r (2*(gridN m)^2) = rank s (2*(gridN m)^2))
    (ho : Observation p.σ m (gridN m) (tau q) r (table m l v)) :
    p.orderedModel.Evaluation q m r (evalQ a q m l n (gridN m) v s)
      (patch a m (gridN m) n s (stateRead m n (move a q m l n v)))
      (table m l v) := by
  have ha := real_state h.ordered hc hn hn' v ho
  have he := p.exact_enumeration
  obtain ⟨hf,had,heq,hg,hr⟩ := patched h (n := n) (s := s)
    (p.orderedModel.rational_list he) ha ho
  refine ⟨⟨hf,ho.rational⟩,had,?_,heq.le.trans ?_,hg,ho,hr,?_⟩
  · obtain ⟨ha',_⟩ := p.orderedModel.state_average (tau_pos q) ho ha hc.source
    have hm := mean_ok h.ordered m n (estimated a q m l n v) (tolerance_pos q)
    rw [tolerance_cast] at hm
    have hp := fees_ok h hc hn hn' v hrs ho
    rw [abs_le] at hm hp ha'
    rw [evalQ,Rat.cast_add,F,Tests.total]
    apply abs_le.mpr
    constructor <;> linarith only [hp.1,hp.2,ha'.1,ha'.2,hm.1,hm.2]
  · obtain ⟨_,hc'⟩ := p.orderedModel.state_average (tau_pos q) ho ha hc.source
    have hm := mean_ok h.ordered m n (estimated a q m l n v) (tolerance_pos q)
    rw [tolerance_cast,abs_le] at hm
    rw [evalQ,Rat.cast_add]
    linarith only [hc',hm.1,fees_nn a q m l n (gridN m) v s]
  intro j hj
  obtain ⟨_,hl,_,_⟩ := p.orderedModel.from_checks hc
  rw [patch,show p.orderedModel.x j = states j from rfl,write_eq RationalOrder.states_injective _ _ hj.1]
  exact (le_mul_of_one_le_left (abs_nonneg _) (p.orderedModel.modulus_one m)).trans
    (label_est h hl hn hc.rounding hj hrs).2.2

end Wits.Gaussian.Oracle

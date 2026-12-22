/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RationalLabels

@[expose] public section
/- Finite scoring on rational inputs. Here l is the receiver resolution
   and n is the state resolution. All probabilities are computed by Quad. -/
open MeasureTheory
namespace Wits.Gaussian.Quad
open Search Grid Cutoff RationalOrder Parameters
set_option maxHeartbeats 1800000

def chargeQ (k σ : ℚ) (q m l n N : ℕ) (v : ℤ → ℚ) (s : Bits) (j : ℕ) :=
  if selected m N j then
    let a := rowPrice k m l v (atIndex j) (updateValue k σ m N n s j) (tolerance q)
    max (min 1 (a-rationalState m n (estimate k q m l n v) (atIndex j))) 0
  else 0
def subtotalQ (k σ : ℚ) (q m l n N : ℕ) (v : ℤ → ℚ) (s : Bits) :=
  ∑ j ∈ Finset.range N, weightQ j * chargeQ k σ q m l n N v s j
def scoreQ (k σ : ℚ) (q m l n N : ℕ) (v : ℤ → ℚ) (s : Bits) :=
  signalMean σ m n (estimate k q m l n v) (tolerance q) + subtotalQ k σ q m l n N v s

theorem subtotalQ_nn (k σ : ℚ) (q m l n N : ℕ) (v : ℤ → ℚ) (s : Bits) :
    0 ≤ (subtotalQ k σ q m l n N v s:ℝ) := by
  apply Rat.cast_nonneg.mpr
  refine Finset.sum_nonneg fun j _ => mul_nonneg (by unfold weightQ;positivity) ?_
  unfold chargeQ
  split
  · exact le_max_right _ _
  exact le_rfl

variable (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k) (hs : (σ:ℝ) = p.σ)
include hk hs
theorem subtotalQ_ok {q m l n : ℕ}
    (hc : p.orderedModel.Checks q m) (hn : p.orderedModel.modulus m * mesh n ≤ tau q)
    (hn' : m ≤ n) (v : ℤ → ℚ) {r s : Bits}
    (hrs : rank r (2*(gridN m)^2) = rank s (2*(gridN m)^2))
    (ho : Observation p.σ m (gridN m) (tau q) r (table m l v)) :
    |(subtotalQ k σ q m l n (gridN m) v s:ℝ) -
        ∑' j, p.orderedModel.family.tests.charge r j| ≤ 11*tau q := by
  obtain ⟨_,hl,_,hw⟩ := p.orderedModel.from_checks hc
  have ha := computed_state p.orderedModel hk hc hn hn' v ho
  simp only [subtotalQ,Rat.cast_sum,Rat.cast_mul,weightQ_eq p]
  apply penalty_error _ r m (gridN m) (tau_pos q) hw
  · intro j hj hx
    have hu : p.orderedModel.includedAt m (gridN m) j := ⟨hj,hx⟩
    have hs' := (selected_iff p _ _ _).mpr hu
    let b := updateValue k σ m (gridN m) n s j
    have he := rowPrice_ok (k := k) (tolerance_pos q) m l v (atIndex j) b
    rw [hk,tolerance_cast] at he
    have heq : b = p.orderedModel.labelValue m (gridN m) n s j :=
      updateValue_eq p hk hs _ _ _ _ _
    have hd := p.orderedModel.price_bound hl hn hc.rounding hu hrs ho ha
      (rowPrice k m l v (atIndex j) b (tolerance q)) (by rw [← heq];exact he)
    simp only [chargeQ,if_pos hs',Rat.cast_max,Rat.cast_min,Rat.cast_sub,Rat.cast_one,
      Rat.cast_zero,state_ok]
    exact hd
  intro j _ hx
  have h : ¬ selected m (gridN m) j := fun hh =>
    not_le_of_gt hx (((selected_iff p _ _ _).mp hh).2)
  simp [chargeQ,h]

theorem computed_evaluation {q m l n : ℕ}
    (hc : p.orderedModel.Checks q m) (hn : p.orderedModel.modulus m * mesh n ≤ tau q)
    (hn' : m ≤ n) (v : ℤ → ℚ) {r s : Bits}
    (hrs : rank r (2*(gridN m)^2) = rank s (2*(gridN m)^2))
    (ho : Observation p.σ m (gridN m) (tau q) r (table m l v)) :
    p.orderedModel.Evaluation q m r (scoreQ k σ q m l n (gridN m) v s)
      (p.orderedModel.edited m (gridN m) n s (stateRead m n (action k q m l n v)))
      (table m l v) := by
  have ha := computed_state p.orderedModel hk hc hn hn' v ho
  have he := p.exact_enumeration
  obtain ⟨hf,had,heq,hg,hr⟩ := p.orderedModel.edited_table (n := n) (s := s)
    (p.orderedModel.rational_list he) ha ho
  refine ⟨⟨hf,ho.rational⟩,had,?_,heq.le.trans ?_,hg,ho,hr,?_⟩
  · obtain ⟨ha',_⟩ := p.orderedModel.state_average (tau_pos q) ho ha hc.source
    have hm := signalMean_ok p.orderedModel hs (tolerance_pos q) m n (estimate k q m l n v)
    rw [tolerance_cast] at hm
    have hp := subtotalQ_ok p hk hs hc hn hn' v hrs ho
    rw [abs_le] at hm hp ha'
    rw [scoreQ,Rat.cast_add,F,Tests.total]
    apply abs_le.mpr
    constructor <;> linarith only [hp.1,hp.2,ha'.1,ha'.2,hm.1,hm.2]
  · obtain ⟨_,hc'⟩ := p.orderedModel.state_average (tau_pos q) ho ha hc.source
    have hm := signalMean_ok p.orderedModel hs (tolerance_pos q) m n (estimate k q m l n v)
    rw [tolerance_cast,abs_le] at hm
    rw [scoreQ,Rat.cast_add]
    linarith only [hc',hm.1,subtotalQ_nn k σ q m l n (gridN m) v s]
  intro j hj
  obtain ⟨_,hl,_,_⟩ := p.orderedModel.from_checks hc
  rw [edited,write_eq he.1 _ _ hj.1]
  exact (le_mul_of_one_le_left (abs_nonneg _) (p.orderedModel.modulus_one m)).trans
    (p.orderedModel.labels_estimate hl hn hc.rounding hj hrs).2.2
end Wits.Gaussian.Quad

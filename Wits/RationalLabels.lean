/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ExecutableState

@[expose] public section
/- The exact rational labels, endpoint exceptions, and weights of
   Section 4, including nonpositive test points and zero padding. -/
namespace Wits.Gaussian.Quad
open Search Grid Cutoff RationalOrder
set_option maxHeartbeats 1150000
def selected (m N j : ℕ) := j < N ∧ |atIndex j| ≤ (m:ℚ)/8
instance (m N j : ℕ) : Decidable (selected m N j) := by unfold selected;infer_instance
def digit (s : Bits) (b : Bool) (N j : ℕ) : ℚ :=
  1-2*((rank (strand s b j) N:ℚ)*(1/2:ℚ)^N)
def rounded (n : ℕ) (x : ℚ) : ℚ := (⌊x*((n:ℚ)+1)⌋:ℚ)/((n:ℚ)+1)
def updateValue (k σ : ℚ) (m N n : ℕ) (s : Bits) (j : ℕ) : ℚ :=
  if selected m N j then
    rounded n ((2*|atIndex j|+(2+2*(σ+1))/k) * digit s true N j)
  else 0
def weightQ (j : ℕ) := (1/2:ℚ)^(j+1+⌈(atIndex j)^2⌉₊)

theorem selected_iff (p : Parameters) (m N j : ℕ) :
    selected m N j ↔ p.orderedModel.includedAt m N j := by
  change (j < N ∧ |atIndex j| ≤ (m:ℚ)/8) ↔ (j < N ∧ |(atIndex j:ℝ)| ≤ (m:ℝ)/8)
  have h : |(atIndex j:ℝ)| ≤ (m:ℝ)/8 ↔ |atIndex j| ≤ (m:ℚ)/8 := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    rfl
  rw [h]

theorem digit_cast (s : Bits) (b : Bool) {N j : ℕ} (hj : j < N) :
    (digit s b N j:ℝ) = value (strand (trunc (2*N^2) s) b j) := by
  rw [read_bits hj]
  simp [digit,coeff,fraction]

theorem rounded_eq (n : ℕ) (x : ℚ) : rounded n x = down n x := by
  unfold rounded down label node
  rw [← Rat.floor_cast (α := ℝ) (x*((n:ℚ)+1))]
  push_cast
  rfl

theorem updateValue_eq (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k) (hs : (σ:ℝ) = p.σ)
    (m N n : ℕ) (s : Bits) (j : ℕ) :
    updateValue k σ m N n s j = p.orderedModel.labelValue m N n s j := by
  rw [updateValue,Parameters.labelValue]
  by_cases h : selected m N j
  · rw [if_pos h,if_pos ((selected_iff p _ _ _).mp h),rounded_eq,Tests.V]
    push_cast
    rw [digit_cast s true h.1,hk,hs]
    rfl
  rw [if_neg h,if_neg (mt (selected_iff p _ _ _).mpr h)]

theorem weightQ_eq (p : Parameters) (j : ℕ) :
    (weightQ j:ℝ) = p.orderedModel.family.tests.weight j := by
  change (weightQ j:ℝ) = (1/2:ℝ)^(j+1+⌈(atIndex j:ℝ)^2⌉₊)
  unfold weightQ
  rw [← Int.ceil_toNat,← Int.ceil_toNat,← Rat.ceil_cast (α := ℝ) ((atIndex j)^2)]
  push_cast
  rfl

def writeQ (v : ℕ → ℚ) (f : ℚ → ℚ) : ℕ → ℚ → ℚ
  | 0 => f
  | j+1 => fun x => if x = atIndex j then v j else writeQ v f j x

def firstQ (k σ : ℚ) (q m l n N : ℕ) (v : ℤ → ℚ) (s : Bits) :=
  writeQ (updateValue k σ m N n s) (rationalState m n (action k q m l n v)) N

theorem writeQ_eq (v : ℕ → ℚ) (f : ℚ → ℚ) (F : ℝ → ℝ) (hf : ∀ x : ℚ, (f x:ℝ) = F x)
    (N : ℕ) (x : ℚ) : (writeQ v f N x:ℝ) = write states v F N x := by
  induction N with
  | zero => exact hf x
  | succ j ih =>
    rw [writeQ,write]
    by_cases h : x = atIndex j
    · simp [states,h]
    simp [states,h,ih]

theorem firstQ_eq (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k) (hs : (σ:ℝ) = p.σ)
    (q m l n N : ℕ) (v : ℤ → ℚ) (s : Bits) (x : ℚ) :
    (firstQ k σ q m l n N v s x:ℝ) =
      p.orderedModel.edited m N n s (stateRead m n (action k q m l n v)) x := by
  rw [firstQ,writeQ_eq _ _ _ (state_ok _ _ _),funext (updateValue_eq p hk hs m N n s)]
  rfl
end Wits.Gaussian.Quad

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OracleRaw

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Oracle
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

variable {a : Plant} {p : Parameters}
def priceAt (a : Plant) (q m l : ℕ) (v : ℤ → ℚ) (x u : ℚ) :=
  prod (prod a.k a.k) (lit ((u-x)^2)) (tolerance q/2) + price m l v u (tolerance q/2)
def rows (a : Plant) (q m l n : ℕ) (v : ℤ → ℚ) (j : ℤ) :=
  priceAt a q m l v (Quad.center n j)
def move (a : Plant) (q m l n : ℕ) (v : ℤ → ℚ) (j : ℤ) :=
  chooseSignal m n (rows a q m l n v j)
def estimated (a : Plant) (q m l n : ℕ) (v : ℤ → ℚ) (j : ℤ) :=
  rows a q m l n v j (move a q m l n v j)

theorem row_ok (h : Matches a p) (q m l : ℕ) (v : ℤ → ℚ) (x u : ℚ) :
    |(priceAt a q m l v x u:ℝ) - row (p.k^2) (R (table m l v)) x u| ≤ tau q := by
  have ht := half_pos (tolerance_pos q)
  have hh := (h.k.square.mul (const_ok ((u-x)^2))).ok ht
  rw [Rat.cast_pow,Rat.cast_sub] at hh
  rw [priceAt,Rat.cast_add,row,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add hh (price_ok m l v u ht)).trans
  rw [Rat.cast_div,Rat.cast_ofNat,tolerance_cast];linarith

theorem real_state (h : Matches a p) {q m n l : ℕ}
    (hc : p.Checks q m) (hn : p.modulus m * mesh n ≤ Parameters.tau q)
    (hn' : m ≤ n) (v : ℤ → ℚ) {r : Bits}
    (ho : Observation p.σ m (Parameters.gridN m) (Parameters.tau q) r (table m l v)) :
    p.StateData m (Parameters.tau q) r (table m l v)
      (stateRead m n (estimated a q m l n v)) (stateRead m n (move a q m l n v)) := by
  let w := estimated a q m l n v
  let b := move a q m l n v
  obtain ⟨hm,_,hD,_⟩ := p.from_checks hc
  have inside (x : ℝ) (hx : |x| ≤ (m:ℝ)/8) :
      |stateRead m n w x-row (p.k^2) (R (table m l v)) x (stateRead m n b x)| ≤ 2*Parameters.tau q ∧
      |stateRead m n w x-p.family.leastRow (profile r) x| ≤ 5*Parameters.tau q ∧
      p.gap r x (stateRead m n b x) ≤ 9*Parameters.tau q ∧ |stateRead m n b x| ≤ 2*|x|+p.D+1/p.k := by
    obtain ⟨h1,h2⟩ := Parameters.small_cell hm n hx
    rw [state_in _ hx,state_in _ hx]
    let j := cell m n (8*x)
    obtain ⟨hb,hmin⟩ := chooseSignal_ok m n (rows a q m l n v j)
    exact p.accurate_choice hD (Parameters.tau_pos q) (Parameters.tau_bound q) hn
      (table m l v) h1 (rows a q m l n v j) (b j) hb (fun u _ => by simpa only [rows,show (Quad.center n j:ℝ) = (mid n j:ℝ)/8 by simp [Quad.center,mid]] using row_ok h q m l v (Quad.center n j) u)
      hmin r ho x hx h2
  refine ⟨⟨state_finite hn' _,state_finite hn' _⟩,?_,?_,fun x hx => ⟨state_out _ hx,state_out _ hx⟩⟩
  · intro x
    rcases le_or_gt |x| ((m:ℝ)/8) with h|h
    · exact (inside _ h).2.2.2
    rw [state_out _ h,abs_zero]
    have hd : 0 < p.D := p.family.hd
    have := p.hk
    positivity
  intro x hx
  obtain ⟨h1,h2,h3,_⟩ := inside x hx
  exact ⟨h1,h2,h3⟩


end Wits.Gaussian.Oracle

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11BothSides

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

variable {D Bn : ℕ → ℝ → ℝ}

theorem Rows.fixed (s : Rows K D Q) (hb : ∀ n y, Last K (D n) y (Bn n y))
    (hI : IsOpen I) (ho : ∀ v, Opt K Q x v → v ∈ I) :
    ∀ᶠ n in atTop, Bn n x ∈ I := by
  obtain ⟨d,hd,h⟩ := s.localize hI ho
  exact h.mono fun n hn => hn x (by simpa using hd) _ (hb n x).1

theorem Rows.exists_jump (s : Rows K D Q) (hs : Switch K Q x a b)
    (hb : ∀ n y, Last K (D n) y (Bn n y)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∃ y, |y-x| < e ∧ jumpAt (Bn n) y ∧
      |beforeVal (Bn n) y-a| < e ∧ |Bn n y-b| < e := by
  obtain ⟨z,hz,hz'⟩ := exists_between hs.lt
  obtain ⟨d,hd,hm⟩ := s.midpoint hs hb hz hz' he
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hd he)
  have hl : ∀ᶠ n in atTop, Bn n (x-r) < z :=
    s.fixed hb isOpen_Iio fun _ h => lt_of_le_of_lt (ordered s.pos (by linarith) h hs.low) hz
  have hu : ∀ᶠ n in atTop, z < Bn n (x+r) :=
    s.fixed hb isOpen_Ioi fun _ h => lt_of_lt_of_le hz' (ordered s.pos (by linarith) hs.high h)
  have h1 (y) (hy : y ∈ Icc (x-r) (x+r)) : |y-x| < min d e := by
    rw [abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  filter_upwards [hm,hl,hu] with n hn hn' hn''
  have hc : Continuous (D n) := continuous_iff_continuousAt.mpr fun y => (s.analytic n y).continuousAt
  obtain ⟨y,hy,hj⟩ := gap_jump s.pos hc (hb n) (by linarith) hn' hn''
    (fun y hy => (hn y (lt_min_iff.mp (h1 y hy)).1).1)
  obtain ⟨hy1,hy2⟩ := lt_min_iff.mp (h1 _ hy)
  exact ⟨y,hy2,hj,((hn y hy1).2 hj).2.2⟩

def tracks (Bn : ℕ → ℝ → ℝ) (x a b : ℝ) :=
  ∃ d > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∃ y,
    |y-x| < d ∧ jumpAt (Bn n) y ∧
    (∀ t, |t-x| < d → jumpAt (Bn n) t → t = y) ∧
    |y-x| < ε ∧ |beforeVal (Bn n) y-a| < ε ∧ |Bn n y-b| < ε

theorem Rows.tracks_switch (s : Rows K D Q) (hs : Switch K Q x a b)
    (hb : ∀ n y, Last K (D n) y (Bn n y)) : tracks Bn x a b := by
  obtain ⟨z,hz,hz'⟩ := exists_between hs.lt
  obtain ⟨d,hd,hm⟩ := s.midpoint hs hb hz hz' zero_lt_one
  refine ⟨d,hd,?_⟩
  intro ε hε
  filter_upwards [hm,s.exists_jump hs hb (lt_min hd hε)] with n hn hn'
  obtain ⟨y,hy,hj,hl,hr⟩ := hn'
  obtain ⟨hy1,hy2⟩ := lt_min_iff.mp hy
  refine ⟨y,hy1,hj,?_,hy2,(lt_min_iff.mp hl).2,(lt_min_iff.mp hr).2⟩
  have hc : Continuous (D n) := continuous_iff_continuousAt.mpr fun y => (s.analytic n y).continuousAt
  have hu := crossing_unique (I := {t | |t-x| < d}) (z := z) s.pos hc (hb n)
    (fun t ht hj' => ⟨((hn t ht).2 hj').1,((hn t ht).2 hj').2.1⟩)
  intro t ht hj'
  exact hu ⟨ht,hj'⟩ ⟨hy1,hj⟩

end Wits.Gaussian.V11

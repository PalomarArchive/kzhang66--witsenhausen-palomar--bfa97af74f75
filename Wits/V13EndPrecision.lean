/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13EndUnbounded

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}
open Knots Knots.Algo Oracle
variable {a : Plant} {q : ℕ} {x y u v l r M z : ℝ} {A B : ℝ → ℝ}
open TableBound
variable {L : ℚ} {x' y' u' v' : ℝ}

open Sharp

theorem squeeze_strict {B : ℕ → Band} {e : ℚ} (h : Tracks B x)
    (hb : shrinks B) (he : 0 < e) : |(squeezeBand B hb e:ℝ)-x| < e := by
  let n := Nat.find (hb e he)
  have hh : ((B n).hi:ℝ)-(B n).lo < e := by exact_mod_cast Nat.find_spec (hb e he)
  rw [squeezeBand,dif_pos he]
  change |((B n).lo:ℝ)-x| < e
  rw [abs_of_nonpos (sub_nonpos.mpr (h.left n))]
  linarith only [hh,h.right n]

theorem exact_quote (h : Matches a p) (q : ℕ) {X : ℕ → ℚ} (hx : Monotone X)
    (F : Offers) {e : ℚ} (he : 0 < e) (hij : i ≤ j) (l : ℕ) :
    |(quote a q X F e i j l:ℝ)-trueCost p ((output h).U q) X F i j l| < e := by
  unfold quote trueCost segmentMeter
  rcases (hx hij).eq_or_lt with hh|hh
  · simp only [hh,lt_self_iff_false,if_false,cost_zero,lit,Rat.cast_zero,sub_self,abs_zero]
    exact_mod_cast he
  rw [if_pos hh]
  have ht := charge_tracks h q (pairCuts (X i) (X j)) (pairSide (X i) (X j))
    (chord (X i) (X j) (F i j l).1 (F i j l).2)
  rw [pair_region hh,segment_expense _ _ _ (Rat.cast_le.mpr hh.le),
    (endpoints hh _ _).1,(endpoints hh _ _).2] at ht
  exact squeeze_strict ht _ he

theorem vanishing_cell (h : Matches a p) (q : ℕ)
    {X Y U V : ℕ → ℝ}
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 x))
    (hb : ∀ᶠ n in atTop, |X n| ≤ L ∧ |Y n| ≤ L ∧ |U n| ≤ L ∧ |V n| ≤ L) :
    Tendsto (fun n => segment p ((output h).U q) (X n) (Y n) (U n) (V n))
      atTop (𝓝 0) := by
  have he := (hy.sub hx).abs.mul_const (market a L:ℝ)
  rw [sub_self,abs_zero,zero_mul] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hb] with n hn
  rw [Real.norm_eq_abs,average_eq,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (over_unit fun _ hz => fee_bound h q (mix_in hn.1 hn.2.1 hz) (mix_in hn.2.2.1 hn.2.2.2 hz))
    (abs_nonneg _)

end Wits.Gaussian.V13.Design.Mesh

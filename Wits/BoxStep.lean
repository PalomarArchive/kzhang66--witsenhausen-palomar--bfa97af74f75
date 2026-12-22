/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.BoxMoment

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.TableBound
open Parameters
set_option maxHeartbeats 2200000
open Finset
set_option maxRecDepth 5000
abbrev Steps := List (ℤ × ℤ)
def ordered (s : Steps) := List.Pairwise (fun x y : ℤ × ℤ => x.1 ≤ y.1) s
def pick (a : ℤ) (s : Steps) (y : ℝ) : ℤ :=
  match s with
  | [] => a
  | (c,b)::t => if y < val c then a else pick b t y
def table (a : ℤ) (s : Steps) (x : ℝ) := val (pick a s x)

def total {α : Type} [Zero α] [Add α] (g : ℤ → ℤ → ℤ → α) (a : ℤ) : Steps → α
  | [] => 0
  | (c,b)::t => g a c b + total g b t

theorem table_meas (a : ℤ) (s : Steps) : Measurable (table a s) := by
  induction s generalizing a with
  | nil => change Measurable (fun _ : ℝ => val a);exact measurable_const
  | cons z t ih =>
    obtain ⟨c,b⟩ := z
    have he : table a ((c,b)::t) = fun y => if y < val c then val a else table b t y := by
      ext y
      simp only [table,pick,apply_ite val]
    rw [he]
    exact Measurable.ite measurableSet_Iio measurable_const (ih b)

theorem table_bdd (a : ℤ) (s : Steps) : ∃ B ≥ (0:ℝ), ∀ y, |table a s y| ≤ B := by
  induction s generalizing a with
  | nil => exact ⟨|val a|,abs_nonneg _,fun _ => le_rfl⟩
  | cons z t ih =>
    obtain ⟨c,b⟩ := z
    obtain ⟨B,hB,hb⟩ := ih b
    refine ⟨max |val a| B, le_trans hB (le_max_right _ _),fun y => ?_⟩
    simp only [table,pick]
    split
    · exact le_max_left _ _
    exact (hb _).trans (le_max_right _ _)

theorem at_left (b c : ℤ) (t : Steps) (ho : ∀ z ∈ t, c ≤ z.1) {y : ℝ} (hy : y < val c) :
    pick b t y = b := by
  cases t with
  | nil => rfl
  | cons w t =>
    obtain ⟨z,a⟩ := w
    have hz : c ≤ z := ho _ (List.mem_cons_self ..)
    have hx : y < val z := hy.trans_le (div_le_div_of_nonneg_right (Int.cast_le.mpr hz) unit_real.le)
    simp [pick,hx]

theorem expect_table (f : ℤ → ℝ → ℝ) (hi : ∀ a, Integrable (f a) noise)
    (u : ℝ) (a : ℤ) (s : Steps) (ho : ordered s) :
    Integrable (fun z => f (pick a s (u+z)) z) noise ∧
    (∫ z, f (pick a s (u+z)) z ∂noise) = (∫ z, f a z ∂noise) +
      total (fun v c w => ∫ z in Set.Ici (val c-u), f w z-f v z ∂noise) a s := by
  induction s generalizing a with
  | nil => exact ⟨hi a,by simp [pick,total]⟩
  | cons w t ih =>
    obtain ⟨c,b⟩ := w
    obtain ⟨hc,ht⟩ := List.pairwise_cons.mp ho
    obtain ⟨hi',he'⟩ := ih b ht
    let d := fun z => f b z-f a z
    have hd : Integrable d noise := (hi b).sub (hi a)
    have hu := hd.indicator (measurableSet_Ici (a := val c-u))
    have h0 : (fun z => f (pick a ((c,b)::t) (u+z)) z) =
        fun z => (f (pick b t (u+z)) z - d z)+(Set.Ici (val c-u)).indicator d z := by
      ext z
      rw [pick]
      by_cases hy : u+z < val c
      · rw [if_pos hy,at_left b c t hc hy,indicator_of_notMem
          (show z ∉ Set.Ici (val c-u) from not_le.mpr (by linarith : z < val c-u))]
        unfold d;ring
      rw [if_neg hy,indicator_of_mem (show z ∈ Set.Ici (val c-u) from sub_le_iff_le_add'.mpr
        (le_of_not_gt hy)),sub_add_cancel]
    rw [h0]
    refine ⟨(hi'.sub hd).add hu,?_⟩
    have hs : Integrable (fun z => f (pick b t (u+z)) z - d z) noise := hi'.sub hd
    rw [integral_add hs hu,integral_sub hi' hd,he',integral_indicator measurableSet_Ici,total]
    unfold d
    rw [integral_sub (hi b) (hi a)]
    ring

theorem val_sub (i j : ℤ) : val (i-j) = val i-val j := by rw [val,Int.cast_sub,sub_div];rfl

end Wits.Gaussian.TableBound

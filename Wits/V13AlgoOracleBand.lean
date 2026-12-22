/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoBounds

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

def readLow (f : Raw) (i : ℕ) := f (step i) - step i
def readHigh (f : Raw) (i : ℕ) := f (step i) + step i
def readBand (f : Raw) (i : ℕ) := Band.mk (readLow f i) (readHigh f i)

variable {x : ℝ} {X : Raw}

theorem readLow_le (h : Valid X x) (i : ℕ) :
    (readLow X i:ℝ) ≤ x ∧ x-2*(step i:ℝ) ≤ (readLow X i:ℝ) := by
  have hh := abs_le.mp (h.ok (step_pos i))
  unfold readLow
  push_cast
  constructor <;> linarith

theorem readHigh_ge (h : Valid X x) (i : ℕ) :
    x ≤ (readHigh X i:ℝ) ∧ (readHigh X i:ℝ) ≤ x+2*(step i:ℝ) := by
  have hh := abs_le.mp (h.ok (step_pos i))
  unfold readHigh
  push_cast
  constructor <;> linarith

theorem low_tends {F : ℕ → Raw} {v : ℕ → ℝ} (h : ∀ i, Valid (F i) (v i))
    (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun i => (readLow (F i) i:ℝ)) atTop (𝓝 x) := by
  have hs := hv.sub (step_zero.const_mul 2)
  rw [mul_zero,sub_zero] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hs hv (fun i => (readLow_le (h i) i).2)
    (fun i => (readLow_le (h i) i).1)

theorem high_tends {F : ℕ → Raw} {v : ℕ → ℝ} (h : ∀ i, Valid (F i) (v i))
    (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun i => (readHigh (F i) i:ℝ)) atTop (𝓝 x) := by
  have hs := hv.add (step_zero.const_mul 2)
  rw [mul_zero,add_zero] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hv hs (fun i => (readHigh_ge (h i) i).1)
    (fun i => (readHigh_ge (h i) i).2)

theorem tracks_raw (h : Valid X x) : Tracks (readBand X) x :=
  ⟨fun i => (readLow_le h i).1,fun i => (readHigh_ge h i).1,
    low_tends (F := fun _ => X) (fun _ => h) tendsto_const_nhds,
    high_tends (F := fun _ => X) (fun _ => h) tendsto_const_nhds⟩

def observation (a : Plant) (q n : ℕ) (I : Band) : Band :=
  ⟨readLow (receiver a q I.lo) n,readHigh (receiver a q I.hi) n⟩

theorem tracks_post (h : Matches a p) (q : ℕ) {L : ℕ → Band} (hl : Tracks L x) :
    Tracks (fun n => observation a q n (L n)) (p.fit ((output h).U q) x) := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ := p.source) ((output h).along.adm q).sig.aemeasurable).mpr inferInstance
  have hm : Monotone (p.fit ((output h).U q)) := post_mono _
  have hc : ContinuousAt (p.fit ((output h).U q)) x := (Inline.receiver_analytic _ _).continuousAt
  refine ⟨fun i => ((readLow_le (receiver_valid h q (L i).lo) i).1).trans (hm (hl.left i)),
    fun i => (hm (hl.right i)).trans (readHigh_ge (receiver_valid h q (L i).hi) i).1,?_,?_⟩
  · exact low_tends (F := fun i => receiver a q (L i).lo) (fun i =>
      receiver_valid h q (L i).lo) (hc.tendsto.comp hl.low)
  exact high_tends (F := fun i => receiver a q (L i).hi) (fun i =>
    receiver_valid h q (L i).hi) (hc.tendsto.comp hl.high)

end Wits.Gaussian.V13.Knots.Algo

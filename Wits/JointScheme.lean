/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PinTheorem

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000

/- The local approximants use the original T outside their own interval.
   A common receiver is fitted only once after assembling the signal. -/
structure Family (ι : Type) (p : Parameters) (T : ℝ → ℝ) where
  a : ι → ℝ
  b : ι → ℝ
  sep : Pairwise fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))
  H : ∀ i, Branch p (a i) (b i)
  common : ∀ i, (H i).T = T
  E : ι → Set ℝ
  ends : ∀ i, E i ⊆ {a i,b i}
  L : ι → ℕ → ℕ
  growth : ∀ i, Tendsto (L i) atTop atTop
  M : ∀ i n, Mesh (a i) (b i) (L i n)
  grade : ∀ i n, (H i).graded (M i n)
  U : ι → ℕ → ℝ → ℝ
  proj : ∀ i n, (H i).pinned (E i) (M i n) (U i n)
  s : ι → ℝ
  pos : ∀ i, 0 < s i
  share : ∀ i, Tendsto (fun n => (L i n:ℝ)/(n:ℝ)) atTop (𝓝 (s i))

namespace Family
open Branch
variable {ι : Type} [Fintype ι] [Nonempty ι] {p : Parameters} {T : ℝ → ℝ} (G : Family ι p T)

def D (i : ι) := Icc (G.a i) (G.b i)
def region := ⋃ i, G.D i
def join (n : ℕ) (x : ℝ) := T x + ∑ i, (G.U i n x - T x)

omit [Fintype ι] [Nonempty ι] in
theorem outside (i : ι) (n : ℕ) {x : ℝ} (hx : x ∉ G.D i) : G.U i n x = T x := by
  rw [(G.proj i n).1 x hx,G.common]
omit [Nonempty ι] in
theorem inside (i : ι) (n : ℕ) {x : ℝ} (hx : x ∈ G.D i) : G.join n x = G.U i n x := by
  rw [join,Finset.sum_eq_single i]
  · ring
  · intro j _ hj
    rw [G.outside j n (fun hy => Set.disjoint_left.mp (G.sep hj) hy hx),sub_self]
  simp
omit [Nonempty ι] in
theorem away (n : ℕ) {x : ℝ} (hx : x ∉ G.region) : G.join n x = T x := by
  rw [join,Finset.sum_eq_zero,add_zero]
  intro i _
  exact sub_eq_zero.mpr (G.outside i n (fun hy => hx (mem_iUnion.mpr ⟨i,hy⟩)))

omit [Nonempty ι] in
theorem sum_rule (n : ℕ) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    F x (G.join n x)-F x (T x) = ∑ i, (F x (G.U i n x)-F x (T x)) := by
  by_cases hx : x ∈ G.region
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [G.inside i n hi,Finset.sum_eq_single i]
    · intro j _ hj
      rw [G.outside j n (fun h => Set.disjoint_left.mp (G.sep hj) h hi),sub_self]
    simp
  rw [G.away n hx,sub_self]
  symm
  exact Finset.sum_eq_zero fun i _ => by
    rw [G.outside i n (fun h => hx (mem_iUnion.mpr ⟨i,h⟩)),sub_self]

omit [Nonempty ι] in
theorem region_meas : MeasurableSet G.region := MeasurableSet.iUnion (fun _ => measurableSet_Icc)
omit [Fintype ι] in
theorem region_mass : 0 < p.source.real G.region := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (G.H i).source_positive.trans_le (measureReal_mono (subset_iUnion G.D i))
end Family
end Wits.Gaussian.Spline

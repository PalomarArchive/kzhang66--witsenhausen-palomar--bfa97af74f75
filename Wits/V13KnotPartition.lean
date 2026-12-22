/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13KnotFlux

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Knots
open Central Refit Stage
variable {M r v m ρ : ℝ} {s : Set ℝ} {μ : Measure ℝ}

variable {ι : Type} [Fintype ι]
structure Partition (p : Parameters) (ι : Type) where
  cell : ι → Set ℝ
  center : ι → ℝ
  meas : ∀ i, MeasurableSet (cell i)
  interval : ∀ i, OrdConnected (cell i)
  disjoint : ∀ x, ∃! i, x ∈ cell i
  centroid : ∀ i, mean p (cell i) (center i)

def Hcell (p : Parameters) (A : ℝ → ℝ) (s : Set ℝ) (m : ℝ) :=
    p.source.real s * sInf (range (bill p A m)) +
      p.k^2*(∫ x in s, (x-m)^2 ∂p.source)
def table (G : Partition p ι) (A : ℝ → ℝ) :=
    ∑ i, Hcell p A (G.cell i) (G.center i)

theorem const_formula (p : Parameters) (A : ℝ → ℝ) (hm : mean p s m) (v : ℝ) :
    (∫ x in s, bill p A x v ∂p.source) =
      p.source.real s * bill p A m v + p.k^2*(∫ x in s, (x-m)^2 ∂p.source) := by
  have hc : (∫ x in s, x ∂p.source) = (p.source.restrict s).real univ*m := by
    simpa [Measure.real,mean] using hm
  have hi := (id_int p).integrableOn (s := s)
  have hj := p.source_moment.1.integrableOn (s := s)
  have he := Cells.row_integral 1 (fun _ => 0) m hi hj hc
  have hf := Cells.row_integral (p.k^2) (R (p.fit A)) v hi hj hc
  simp only [row,one_mul,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at he
  have hu (x : ℝ) : (m-x)^2 = (x-m)^2 := by ring
  simp_rw [hu] at he
  have hh : (p.source.restrict s).real univ = p.source.real s := by simp [Measure.real]
  rw [hh] at hf he
  unfold bill
  rw [hf,he]
  ring

theorem best_constant (h : Response p A B) (hm : mean p s m) :
    Hcell p A s m = (∫ x in s, bill p A x (B m) ∂p.source) ∧
      ∀ v, Hcell p A s m ≤ ∫ x in s, bill p A x v ∂p.source := by
  have he : sInf (range (bill p A m)) = bill p A m (B m) := by
    apply IsLeast.csInf_eq
    refine ⟨mem_range_self _,?_⟩
    rintro _ ⟨w,rfl⟩
    exact h.opt m w
  rw [Hcell,he,const_formula p A hm]
  refine ⟨rfl,fun v => ?_⟩
  rw [const_formula p A hm]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.opt m v) measureReal_nonneg) le_rfl

theorem Partition.sum_integrals (G : Partition p ι) (hi : Integrable F μ) :
    (∫ x, F x ∂μ) = ∑ i, ∫ x in G.cell i, F x ∂μ := by
  have he (x : ℝ) : (∑ i, (G.cell i).indicator F x) = F x := by
    obtain ⟨i,hi,honly⟩ := G.disjoint x
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj =>
      indicator_of_notMem (show x ∉ G.cell j from fun hh => hj (honly j hh)) F),indicator_of_mem hi]
  have ht := integral_finsetSum (μ := μ) Finset.univ (f := fun i => (G.cell i).indicator F)
    (fun i _ => hi.indicator (G.meas i))
  simp_rw [he,integral_indicator (G.meas _)] at ht
  exact ht

theorem Partition.sum_weights (G : Partition p ι) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∑ i, μ.real (G.cell i)) = 1 := by
  simpa [Measure.real,integral_const,smul_eq_mul] using
    (G.sum_integrals (integrable_const (μ := μ) (1:ℝ))).symm
end Knots

end Wits.Gaussian.V13

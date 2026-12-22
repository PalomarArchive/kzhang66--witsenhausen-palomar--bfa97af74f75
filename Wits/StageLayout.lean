/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageCells

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Stage
open Parameters TableBound Transfer Wide
set_option maxHeartbeats 1050000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}
variable {c s l o α ρ β R₀ : ℝ}
open Real (exp log arctan)
variable {f g : ℝ → ℝ}
variable {δ : ℝ} {G : Set ℝ} {C : Finset ℝ}

structure Layout (G : Set ℝ) (f g : ℝ → ℝ) (α b δ : ℝ) : Prop where
  small : 0 < α
  tiny : α < 1/16
  pos : 0 < b
  fine : 0 < δ
  size : 2*δ ≤ b/2
  basic : ∀ u ∈ G, 0 ≤ f u ∧ 0 ≤ g u ∧ f u+g u < b^2/4
  gap : ∀ u ∈ G, ∀ v ∈ G, δ ≤ |u-v| → b/2 < |u-v|
  bound : ∀ u ∈ G, ∀ v ∈ G, δ ≤ v-u →
    side α b (g u) + side α b (f v) ≤ v-u

def cluster (G : Set ℝ) (δ v : ℝ) := {u ∈ G | |u-v| < δ}
def choosePoint (f g : ℝ → ℝ) (δ : ℝ) (C : Set ℝ) := Classical.epsilon
  (fun z => z ∈ C ∧ f z + g z < sInf ((fun u => f u+g u) '' C) + δ)
def centers (G : Set ℝ) (f g : ℝ → ℝ) (δ : ℝ) :=
  {v ∈ G | choosePoint f g δ (cluster G δ v) = v}

theorem joined (hl : Layout G f g α b δ) (hu : u ∈ G) (hv : v ∈ G) (h : |u-v| < δ) :
    cluster G δ u = cluster G δ v := by
  have ht : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, |x-y| < δ → |y-z| < δ → |x-z| < δ := by
    intro x hx y _ z hz hh hi
    by_contra! hh'
    linarith [hl.gap x hx z hz hh',abs_sub_le x y z,hl.size]
  ext x
  exact ⟨fun hx => ⟨hx.1,ht x hx.1 u hu v hv hx.2 h⟩,fun hx =>
    ⟨hx.1,ht x hx.1 v hv u hu hx.2 (by rw [abs_sub_comm];exact h)⟩⟩

theorem rep (hl : Layout G f g α b δ) (hv : v ∈ G) :
    ∃ z ∈ centers G f g δ, |z-v| < δ ∧ f z+g z < f v+g v+δ := by
  let C := cluster G δ v
  let F := fun u => f u+g u
  have hC : v ∈ C := ⟨hv,by simpa using hl.fine⟩
  have hm : BddBelow (F '' C) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact add_nonneg (hl.basic _ hx.1).1 (hl.basic _ hx.1).2.1
  have he : ∃ z, z ∈ C ∧ F z < sInf (F '' C) + δ := by
    obtain ⟨_,⟨x,hx,rfl⟩,ht⟩ := exists_lt_of_csInf_lt
      (show (F '' C).Nonempty from ⟨F v,v,hC,rfl⟩) (lt_add_of_pos_right _ hl.fine)
    exact ⟨x,hx,ht⟩
  let z := choosePoint f g δ C
  have hh : z ∈ C ∧ F z < sInf (F '' C) + δ := Classical.epsilon_spec he
  refine ⟨z,⟨hh.1.1,?_⟩,hh.1.2,hh.2.trans_le (add_le_add_left ?_ _)⟩
  · rw [joined hl hh.1.1 hv hh.1.2]
  exact csInf_le hm ⟨v,hC,rfl⟩

theorem apart_centers (hl : Layout G f g α b δ) (hu : u ∈ centers G f g δ)
    (hv : v ∈ centers G f g δ) (hne : u ≠ v) : δ ≤ |u-v| := by
  by_contra! h
  exact hne (hu.2.symm.trans ((congrArg (choosePoint f g δ) (joined hl hu.1 hv.1 h)).trans hv.2))

theorem disjoint_cells (hl : Layout G f g α b δ)
    (hu : u ∈ centers G f g δ) (hv : v ∈ centers G f g δ) (hne : u ≠ v) :
    Disjoint (cell f g α b u) (cell f g α b v) := by
  have h := apart_centers hl hu hv hne
  apply disjoint_left.mpr
  intro x hx hy
  rcases le_total u v with h1|h1
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h1)] at h
    linarith [hl.bound u hu.1 v hv.1 h,hx.2,hy.1]
  rw [abs_of_nonneg (sub_nonneg.mpr h1)] at h
  linarith [hl.bound v hv.1 u hu.1 h,hx.1,hy.2]

end Wits.Gaussian.Stage

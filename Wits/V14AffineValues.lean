/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14MeanKnots

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search V13.Design
variable {p : Parameters} {T S H : ℝ → ℝ} {K : Set ℝ}
variable {a b t w ε δ : ℝ} {C : Finset ℝ}
variable {α x : ℝ} {I : Set ℝ}
open V13.Design.Mesh
variable {U Hs : ℕ → ℝ → ℝ} {D : ℕ → Finset ℝ} {F : ℝ → ℝ}
variable {M : ℕ → ℕ} {B z : ℝ}
variable {m : ℕ} {P : (ℝ → ℝ) → Prop}

def affineCosts (p : Parameters) (P : (ℝ → ℝ) → Prop) (m : ℕ) :=
  {y | ∃ (S h : ℝ → ℝ) (C : Finset ℝ), Admissible p.source S h ∧
    affineAway S C ∧ C.card < m ∧ P S ∧ p.cost S h = y}

def affValue (p : Parameters) (P : (ℝ → ℝ) → Prop) (m : ℕ) :=
  sInf (affineCosts p P m)

def scaledValue (p : Parameters) (P : (ℝ → ℝ) → Prop) (m : ℕ) :=
  (m:ℝ)^4 * (affValue p P m - p.optimum)

def upperDesign (p : Parameters) :=
  ∀ T ∈ p.canonical, Integrable (Mesh.weight p T) ∧
    ∀ y > coeff p T, ∀ᶠ m : ℕ in atTop,
      ∃ S h C, Admissible p.source S h ∧ affineAway S C ∧ C.card < m ∧
        Monotone S ∧ (m:ℝ)^4 * (p.cost S h - p.optimum) < y

theorem affine_costs_nonempty (p : Parameters) (hm : 0 < m)
    (hP : ∀ S, Monotone S → P S) : (affineCosts p P m).Nonempty := by
  refine ⟨_,_,_,∅,p.zero_policy.1,?_,by simpa using hm,hP _ monotone_const,rfl⟩
  exact fun a b _ _ => ⟨0,0,by simp⟩

theorem value_le {h : ℝ → ℝ} (ha : Admissible p.source S h)
    (hf : affineAway S C) (hc : C.card < m) (hp : P S) : affValue p P m ≤ p.cost S h := by
  apply csInf_le
  · refine ⟨p.optimum,?_⟩
    rintro _ ⟨S',h',C',ha',_,_,_,rfl⟩
    exact cost_lower p.Kpos ha'
  exact ⟨S,h,C,ha,hf,hc,hp,rfl⟩

theorem affine_competitor (p : Parameters) (hm : 0 < m) (hP : ∀ S, Monotone S → P S)
    (n : ℕ) :
    ∃ S h C, Admissible p.source S h ∧ (affineAway S C ∧ C.card ≤ m) ∧
      C.card < m ∧ P S ∧
      (m:ℝ)^4 * (p.cost S h - p.optimum) < scaledValue p P m + η n := by
  have hp : 0 < (m:ℝ)^4 := by positivity
  have he : affValue p P m < affValue p P m + η n/(m:ℝ)^4 :=
    lt_add_of_pos_right _ (div_pos (eta_pos n) hp)
  obtain ⟨y,⟨S,h,C,ha,hf,hc,hs,rfl⟩,hy⟩ := exists_lt_of_csInf_lt
    (affine_costs_nonempty p hm hP) he
  refine ⟨S,h,C,ha,⟨hf,hc.le⟩,hc,hs,?_⟩
  have hu := (lt_div_iff₀ hp).mp (show p.cost S h - affValue p P m < η n/(m:ℝ)^4
    by linarith only [hy])
  unfold scaledValue
  linarith only [hu]

theorem upper_value (hu : upperDesign p) (hP : ∀ S, Monotone S → P S)
    (ht : T ∈ p.canonical) (hb : coeff p T < B) :
    ∀ᶠ m in atTop, scaledValue p P m < B := by
  filter_upwards [(hu T ht).2 _ hb] with m h
  obtain ⟨S,g,C,ha,hf,hc,hs,hb'⟩ := h
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (value_le ha hf hc (hP _ hs)) p.optimum) (by positivity : 0 ≤ (m:ℝ)^4)).trans_lt hb'

end Wits.Gaussian.V14

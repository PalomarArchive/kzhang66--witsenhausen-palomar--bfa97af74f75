/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideBad

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}

def height (T : ℝ → ℝ) (r : ℝ) := T r-leftSignal T r
def traceSet (T : ℝ → ℝ) (M : ℝ) := {r | |r| ≤ M ∧ 0 < height T r}
open scoped Classical in
def points (T : ℝ → ℝ) (M : ℝ) :=
  if h : (traceSet T M).Finite then h.toFinset else ∅
theorem point_iff (ht : T ∈ p.canonical) (M r : ℝ) :
    r ∈ points T M ↔ |r| ≤ M ∧ 0 < height T r := by
  classical
  obtain ⟨C,hC⟩ := Sharp.compact_jumps ht M
  have hf : (traceSet T M).Finite := by
    apply (C.finite_toSet.image (fun x : Gain.jumps T => x.val)).subset
    rintro x ⟨hx,hh⟩
    let c : Gain.jumps T := ⟨x,sub_pos.mp hh⟩
    exact ⟨c,hC c hx,rfl⟩
  rw [points,dif_pos hf,hf.mem_toFinset]
  rfl

def marks (p : Parameters) (T : ℝ → ℝ) (a M γ : ℝ) :=
  (points T (M*p.σ)).filter fun r => γ*a ≤ height T r
def unusual (p : Parameters) (T : ℝ → ℝ) (a M γ η : ℝ) :=
  (marks p T a M γ).filter fun r =>
    height T r < (4-η)*a ∨ (4+η)*a < height T r
def frequency (p : Parameters) (T : ℝ → ℝ) (a M γ : ℝ) :=
  ((marks p T a M γ).card:ℝ) * (a/p.σ)
def shareBad (p : Parameters) (T : ℝ → ℝ) (a M γ η : ℝ) :=
  ((unusual p T a M γ η).card:ℝ) * (a/p.σ)

theorem marked_iff (ht : T ∈ p.canonical) (ha : 0 < a) (hγ : 0 < γ) (M r : ℝ) :
    r ∈ marks p T a M γ ↔ |r| ≤ M*p.σ ∧ γ*a ≤ T r-leftSignal T r := by
  rw [marks,Finset.mem_filter,point_iff ht]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mul_pos hγ ha).trans_le h.2⟩,h.2⟩⟩

theorem union_bound (C : Finset ℝ) {D : Set ℝ} (hb : volume D ≠ ⊤)
    (p : Parameters) (M : ℝ) (h : 0 ≤ d) (hu : d ≤ 2*M)
    (cover : ∀ x ∈ Icc (-M) (M-d), x ∉ D → x+d ∉ D →
      ∃ r ∈ C, x ∈ Icc (r/p.σ-d) (r/p.σ)) :
    2*M-d ≤ 2*volume.real D+C.card*d := by
  let E := fun r => Icc (r/p.σ-d) (r/p.σ)
  let B := (fun x => x+d) ⁻¹' D
  have he : volume B = volume D := measure_preimage_add_right _ _ _
  have hf : volume (⋃ r ∈ C, E r) < ⊤ :=
    measure_biUnion_lt_top C.finite_toSet (fun _ _ => measure_Icc_lt_top)
  have h1 : volume (D ∪ B) < ⊤ := (measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hb,by rw [he];exact lt_top_iff_ne_top.mpr hb⟩)
  have hs : Icc (-M) (M-d) ⊆ (D ∪ B) ∪ ⋃ r ∈ C, E r := by
    intro x hx
    by_cases h' : x ∈ D ∪ B
    · exact .inl h'
    rw [mem_union,not_or] at h'
    obtain ⟨r,hr,he⟩ := cover x hx h'.1 h'.2
    exact .inr (mem_biUnion hr he)
  have hh := measureReal_mono (μ := volume) hs
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h1,hf⟩)).ne
  rw [Real.volume_real_Icc_of_le (by linarith)] at hh
  have hi := hh.trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_biUnion_finset_le C E)))
  have hw (r : ℝ) : volume.real (E r) = d := by
    unfold E
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hr : volume.real B = volume.real D := congrArg ENNReal.toReal he
  simp only [hw,hr,Finset.sum_const,nsmul_eq_mul] at hi
  linarith
end Wits.Gaussian.Wide

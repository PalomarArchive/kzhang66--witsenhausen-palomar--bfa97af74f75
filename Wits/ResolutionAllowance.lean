/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionAnchor

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

variable {N i : ℕ} {x q a : ℝ}

def coverDist (N i : ℕ) (q x : ℝ) :=
  (1-2*q)*F x+((q*(2*i+1)-i)/N)
theorem cover_bound (hi : i < N) (hq : a ∈ band N i) (hx : x ∈ cell N i) :
    |F x-F a| ≤ coverDist N i (N*F a-i) x := by
  let t : ℝ := N*F x - i
  let u : ℝ := N*F a - i
  have ht := inside hx
  have ht1 : 0 ≤ t := sub_nonneg.mpr ht.1
  have ht2 : t ≤ 1 := by unfold t;linarith [ht.2]
  have hu1 : 0 ≤ u := sub_nonneg.mpr hq.1
  have hu2 : u ≤ 1 := by unfold u;linarith [hq.2]
  have he : |t-u| ≤ (1-2*u)*t+u := by
    apply abs_le.mpr
    constructor
    · nlinarith only [mul_nonneg ht1 (sub_nonneg.mpr hu2)]
    nlinarith only [mul_nonneg hu1 (sub_nonneg.mpr ht2)]
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hi
  rw [show t-u = N*(F x-F a) by unfold t u;ring,abs_mul,abs_of_pos hn] at he
  apply le_of_mul_le_mul_left _ hn
  apply he.trans
  apply le_of_eq
  unfold t u coverDist
  rw [mul_add,mul_div_cancel₀ _ hn.ne'];ring
theorem cover_mean (hi : i < N) (q : ℝ) :
    Integrable (coverDist N i q) noise ∧
    (∫ x in cell N i, coverDist N i q x ∂noise) = 1/(2*(N:ℝ)^2) := by
  refine ⟨(F_integrable.const_mul _).add (integrable_const _),?_⟩
  unfold coverDist
  rw [integral_add (F_integrable.const_mul _).integrableOn (integrable_const _),integral_const_mul,
    F_cell hi,setIntegral_const,smul_eq_mul,cell_mass hi];ring

def edgeValue (N : ℕ) (A : ℝ) (f : ℝ → ℝ) (i : ℕ) :=
  sSup (insert (-A) (f '' {x | (N:ℝ)*F x ≤ i}))

theorem edge_bounds {A : ℝ} {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ A) (N i : ℕ) :
    -A ≤ edgeValue N A f i ∧ edgeValue N A f i ≤ A := by
  have hh : A ∈ upperBounds (insert (-A) (f '' {x | (N:ℝ)*F x ≤ i})) := by
    rintro w (rfl|⟨z,_,rfl⟩)
    · linarith [abs_nonneg (f 0),hf 0]
    exact (abs_le.mp (hf z)).2
  exact ⟨le_csSup ⟨_,hh⟩ (mem_insert _ _),csSup_le (insert_nonempty _ _) (fun _ h => hh h)⟩

theorem edge_mem {A : ℝ} {f : ℝ → ℝ} (hm : Monotone f) (hf : ∀ x, |f x| ≤ A)
    (hn : 0 < N) (hx : x ∈ band N i) :
    edgeValue N A f i ≤ f x ∧ f x ≤ edgeValue N A f (i+1) := by
  constructor
  · apply csSup_le (insert_nonempty _ _)
    rintro y (rfl|⟨z,hz,rfl⟩)
    · exact (abs_le.mp (hf _)).1
    apply hm
    exact F_strict.le_iff_le.mp (le_of_mul_le_mul_left ((show (N:ℝ)*F z ≤ i from hz).trans hx.1)
      (by positivity : (0:ℝ)<N))
  have hx' : x ∈ {z | (N:ℝ)*F z ≤ (↑(i+1:ℕ):ℝ)} := by simpa using hx.2
  apply le_csSup _ (mem_insert_of_mem _ (mem_image_of_mem f hx'))
  refine ⟨A,?_⟩
  rintro w (rfl|⟨z,_,rfl⟩)
  · linarith [abs_nonneg (f 0),hf 0]
  exact (abs_le.mp (hf z)).2

end Wits.Gaussian.Resolution

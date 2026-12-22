/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RationalNormal

@[expose] public section
/- Exact integrals of the tables in the state and observation grids.
   The final endpoint is a singleton, null under either Gaussian law. -/
open Set MeasureTheory ProbabilityTheory
namespace Wits.Gaussian.Quad
open Grid Cutoff
set_option maxHeartbeats 1500000
def labels (m n : ℕ) := Finset.Ico (-(edge m n)) (edge m n)
def wall (a u : ℚ) (n : ℕ) (i : ℤ) : ℚ := (i/((n:ℚ)+1)-u)/a
noncomputable def slot (a u : ℚ) (n : ℕ) (i : ℤ) :=
  Ico (wall a u n i:ℝ) (wall a u n (i+1):ℝ)
theorem walls {a : ℚ} (ha : 0 < a) (u : ℚ) (n : ℕ) (i : ℤ) :
    wall a u n i ≤ wall a u n (i+1) := by
  unfold wall
  push_cast
  gcongr
  linarith

theorem slot_iff {a : ℚ} (ha : 0 < a) (u : ℚ) (n : ℕ) (i : ℤ) (z : ℝ) :
    z ∈ slot a u n i ↔ label n ((a:ℝ)*z+u) = i := by
  have h : (0:ℝ) < a := by exact_mod_cast ha
  have h1 : (0:ℝ) < (n:ℝ)+1 := by positivity
  rw [slot,mem_Ico,label,Int.floor_eq_iff,wall,wall]
  push_cast
  rw [div_le_iff₀ h,lt_div_iff₀ h,sub_le_iff_le_add,lt_sub_iff_add_lt,div_le_iff₀ h1,
    lt_div_iff₀ h1,mul_comm z]

theorem cell_sum {a : ℚ} (ha : 0 < a) (u : ℚ) (m n : ℕ) (v : ℤ → ℚ) (g : ℝ → ℝ)
    (z : ℝ) (hz : (a:ℝ)*z+u ≠ m) :
    g (table m n v ((a:ℝ)*z+u)) = g 0 + ∑ i ∈ labels m n,
      (slot a u n i).indicator (fun _ => g (v i)-g 0) z := by
  let y := (a:ℝ)*z+u
  have h0 (i : ℤ) (h : i ≠ label n y) : (slot a u n i).indicator (fun _ => g (v i)-g 0) z = 0 :=
    indicator_of_notMem (fun hh => h (((slot_iff ha u n i z).mp hh).symm)) _
  by_cases h : |y| ≤ m
  · have hj : label n y ∈ labels m n :=
      (cell_test _ _ _).mpr ⟨(abs_le.mp h).1,lt_of_le_of_ne (abs_le.mp h).2 hz⟩
    rw [Finset.sum_eq_single_of_mem _ hj (fun i _ hi => h0 i hi),
      indicator_of_mem ((slot_iff ha _ _ _ _).mpr rfl),table,if_pos h,cell,if_neg hz]
    ring
  have hn : label n y ∉ labels m n := fun hj =>
    h (abs_le.mpr ⟨((cell_test _ _ _).mp hj).1,((cell_test _ _ _).mp hj).2.le⟩)
  rw [Finset.sum_eq_zero (fun i hi => h0 i (fun he => hn (he ▸ hi))),table,if_neg h,add_zero]

theorem integral_table (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {a : ℚ} (ha : 0 < a) (u : ℚ) (m n : ℕ) (v : ℤ → ℚ) (g : ℝ → ℝ) :
    (∫ z, g (table m n v ((a:ℝ)*z+u)) ∂μ) = g 0 + ∑ i ∈ labels m n,
      μ.real (slot a u n i)*(g (v i)-g 0) := by
  have hh : (0:ℝ) < a := by exact_mod_cast ha
  have hn : ∀ᵐ z ∂μ, (a:ℝ)*z+u ≠ m := by
    rw [ae_iff]
    refine measure_mono_null (t := {((m:ℝ)-u)/a}) ?_ (measure_singleton _)
    intro z hz
    have he := not_not.mp hz
    rw [mem_singleton_iff,eq_div_iff hh.ne']
    linarith
  let f (i : ℤ) := (slot a u n i).indicator (fun _ => g (v i)-g 0)
  have hi (i) (_ : i ∈ labels m n) : Integrable (f i) μ :=
    (integrable_const _).indicator measurableSet_Ico
  have he : (fun z => g (table m n v ((a:ℝ)*z+u))) =ᵐ[μ]
      (fun z => g 0 + ∑ i ∈ labels m n, f i z) := by
    filter_upwards [hn] with z hz
    exact cell_sum ha u m n v g z hz
  rw [integral_congr_ae he,integral_add (integrable_const _) (integrable_finsetSum _ hi),
    integral_finsetSum _ hi]
  simp [f,slot,integral_indicator_const _ measurableSet_Ico,smul_eq_mul]

theorem signal_integral (p : Parameters) (m n : ℕ) (v : ℤ → ℚ) :
    (∫ x, stateRead m n v x ∂p.source) =
      ∑ i ∈ labels m n, p.source.real (slot 8 0 n i)*(v i:ℝ) := by
  simpa [stateRead] using integral_table p.source (a := 8) (by norm_num) 0 m n v id

theorem risk_integral (m n : ℕ) (v : ℤ → ℚ) (u : ℚ) :
    R (table m n v) u = (u:ℝ)^2+∑ i ∈ labels m n, noise.real (slot 1 u n i)*
      (((u:ℝ)-v i)^2-(u:ℝ)^2) := by
  letI : NullSingletonClass noise := ⟨fun x => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton x)⟩
  simpa [R,noise,add_comm] using integral_table noise (a := 1) (by norm_num) u m n v
    (fun x => ((u:ℝ)-x)^2)
end Wits.Gaussian.Quad

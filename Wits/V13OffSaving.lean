/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffNumerator

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

theorem source_positive (H : Branch p a b) : 0 < p.source.real (Icc a b) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have he := gaussianReal_absolutelyContinuous' 0 p.Vpos h
  rw [Real.volume_Icc,ENNReal.ofReal_eq_zero] at he
  exact not_le.mpr (sub_pos.mpr H.ab) he

def reduced (p : Parameters) (T : ℝ → ℝ) := p.cost T (p.fit T)
def rebate (H : Branch p a b) (P : ℝ → ℝ) := p.cost P (p.fit H.T) - reduced p P
theorem eighth_order (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n))
    (hp : ∀ n, H.projects (M n) (U n)) :
    ∃ C ≥ 0, ∀ᶠ n in atTop, 0 ≤ H.rebate (U n) ∧ H.rebate (U n) ≤ C/(L n:ℝ)^8 := by
  obtain ⟨C,hC,hc⟩ := numerator_rate hl hg hp
  let B := ∫ y, budget (p.source.real (Icc a b)*unitFactor) C y
  refine ⟨|B|,abs_nonneg _,?_⟩
  filter_upwards [hc] with n hn
  have hpos := (M n).hn
  have h := saving (K := p.k^2) (by positivity : 0 < (L n:ℝ)) hC.le p.source_moment.1
    (H.proj_adm (hp n)) H.meas measurableSet_Icc H.source_positive (hp n).1 hn.1 hn.2
  exact ⟨h.1,h.2.trans (div_le_div_of_nonneg_right (le_abs_self B) (by positivity))⟩

end Branch

end Wits.Gaussian.Spline.Off

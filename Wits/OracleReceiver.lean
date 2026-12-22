/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OraclePlan
public import Wits.OraclePoint

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Oracle
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

variable {a : Plant} {p : Parameters}
def entries (a : Plant) (q m : ℕ) (s : Bits) (i : ℤ) : ℚ :=
  point a (100*m^2) s (((i:ℚ)+1/2)/(obsCount (size a.s) q m+1)) (qPrecision (size a.s) q m/2)
noncomputable def received (a : Plant) (q m : ℕ) (s : Bits) :=
  table m (obsCount (size a.s) q m) (entries a q m s)

theorem prec_bound (h : Matches a p) (q m : ℕ) :
    precision m ((size a.s:ℝ)+1) (tau q) ≤ precision m (p.σ+1) (tau q) := by
  have := hs h
  have := p.hs
  have := tau_pos q
  unfold precision;gcongr

theorem obs_ok (h : Matches a p)
    {q m : ℕ} (hc : p.Checks q m) {r s : Bits}
    (hrs : rank r (2*(gridN m)^2) = rank s (2*(gridN m)^2)) :
    Observation p.σ m (gridN m) (tau q) r (received a q m s) := by
  have hp := size_pos a.s
  have hm := (p.from_checks hc).1
  have hN : 100*m^2 ≤ gridN m := le_rfl
  have h1 := obs_mesh hp q m
  have h1' := (mul_le_mul_of_nonneg_right (lip_mono p.hs (hs h) m (gridN m))
    (show 0 ≤ mesh (obsCount (size a.s) q m) by unfold mesh;positivity)).trans h1
  have h0 := prec_bound h q m
  have hf : RationalStep (received a q m s) :=
    tab_finite (show m ≤ obsCount (size a.s) q m from Nat.le_add_right _ _) _
  have ho (y : ℝ) (hy : (m:ℝ) < |y|) : received a q m s y = 0 := by
    simp [received,table,not_le.mpr hy]
  have hd (y : ℝ) (hy : |y| ≤ m) :
      |received a q m s y - trial p.σ (profile r) y| ≤ 2*precision m (p.σ+1) (tau q) := by
    let l := obsCount (size a.s) q m
    let z := mid l (cell m l y)
    obtain ⟨hz,hz'⟩ := mid_correct (n := l) hm hy
    have hJ : 0 ≤ meshL p.σ m (gridN m) := by
      have := scale_pos p.σ
      have := floor_pos p.σ m
      have := p.hs
      unfold meshL B
      positivity
    have h2 := (approx_lip hm p.hs (gridN m) r hz hy).trans (mul_le_mul_of_nonneg_left hz' hJ)
    have h3 := (point_ok h (gridN m) s z).ok (half_pos (qPrecision_pos hp q m))
    rw [Rat.cast_div,Rat.cast_ofNat,qPrecision_eq,← fixed_prefix hrs] at h3
    have h4 := (uniform_receiver hm hN p.hs r hy).trans hc.obs
    rw [received,table,if_pos hy]
    apply (abs_sub_le _ (approx p.σ (gridN m) r z) _).trans
    refine (add_le_add h3 ((abs_sub_le _ (approx p.σ (gridN m) r y) _).trans
      (add_le_add h2 h4))).trans ?_
    change meshL p.σ m (gridN m) * mesh l ≤ _ at h1'
    change precision (m:ℝ) ((size a.s:ℝ)+1) (tau q)/2 + (meshL p.σ m (gridN m) * (mesh l / 2) + precision m (p.σ+1) (tau q)) ≤ _
    linarith only [h1',h0]
  have hu : 2*precision m (p.σ+1) (tau q) ≤ 1 := by
    have := p.hs
    unfold precision
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [tau_bound q,tau_pos q,Nat.cast_nonneg (α := ℝ) m]
  have hg (y : ℝ) : |received a q m s y| ≤ 2*|y|+2*(p.σ+1)+1 := by
    rcases le_or_gt |y| m with h|h
    · linarith only [hu,trial_bound p.hs (profile r) y,
        (abs_sub_abs_le_abs_sub _ _).trans (hd y h)]
    rw [ho y h,abs_zero]
    have := p.hs
    positivity
  refine ⟨hf,ho,hg,hd,?_⟩
  intro K x v hv
  have := p.hs
  apply gaussian_C2 (Nat.cast_nonneg _) (by positivity : 0 ≤ p.σ+1) (tau_pos q).le hv
    hf.meas (trial_cont _ _).measurable hg _ hd hc.noiseTail K x
  exact fun y => (trial_bound p.hs (profile r) y).trans (le_add_of_nonneg_right zero_le_one)


end Wits.Gaussian.Oracle

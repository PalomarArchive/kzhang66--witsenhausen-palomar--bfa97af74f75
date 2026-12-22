/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RationalMeshes

@[expose] public section
/- The receiver array and the complete score for rational parameters.
   The interface takes the stage q, its cutoff m and the bits. -/
namespace Wits.Gaussian.Quad
open Search Grid Cutoff Parameters
set_option maxHeartbeats 1850000
def entriesQ (σ : ℚ) (q m : ℕ) (s : Bits) (i : ℤ) : ℚ :=
  pointQ σ (100*m^2) s (((i:ℚ)+1/2)/(obsCount σ q m+1)) (qPrecision σ q m/2)
def gridScore (k σ : ℚ) (q m : ℕ) (s : Bits) :=
  scoreQ k σ q m (obsCount σ q m) (stateCount m) (100*m^2) (entriesQ σ q m s) s
def gridFirst (k σ : ℚ) (q m : ℕ) (s : Bits) :=
  firstQ k σ q m (obsCount σ q m) (stateCount m) (100*m^2) (entriesQ σ q m s) s
def gridSecond (σ : ℚ) (q m : ℕ) (s : Bits) :=
  rationalRead m (obsCount σ q m) (entriesQ σ q m s)

noncomputable def signalReal (p : Parameters) (k σ : ℚ) (q m : ℕ) (s : Bits) :=
  p.orderedModel.edited m (gridN m) (stateCount m) s
    (stateRead m (stateCount m) (action k q m (obsCount σ q m) (stateCount m) (entriesQ σ q m s)))
noncomputable def receiveReal (σ : ℚ) (q m : ℕ) (s : Bits) :=
  table m (obsCount σ q m) (entriesQ σ q m s)

theorem read_grid (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k) (hs : (σ:ℝ) = p.σ)
    (q m : ℕ) (s : Bits) (x y : ℚ) :
    (gridFirst k σ q m s x:ℝ) = signalReal p k σ q m s x ∧
    (gridSecond σ q m s y:ℝ) = receiveReal σ q m s y :=
  ⟨firstQ_eq p hk hs _ _ _ _ _ _ _ _,read_ok _ _ _ _⟩

theorem computed_obs (p : Parameters) {σ : ℚ} (hs : (σ:ℝ) = p.σ)
    {q m : ℕ} (hc : p.orderedModel.Checks q m) {r s : Bits}
    (hrs : rank r (2*(gridN m)^2) = rank s (2*(gridN m)^2)) :
    Observation p.σ m (gridN m) (tau q) r (receiveReal σ q m s) := by
  have hp : 0 < σ := by exact_mod_cast (show 0 < (σ:ℝ) by rw [hs];exact p.hs)
  have hm := (p.orderedModel.from_checks hc).1
  have hN : 100*m^2 ≤ gridN m := le_rfl
  have h1 := obs_mesh hp q m
  rw [hs] at h1
  have hf : RationalStep (receiveReal σ q m s) :=
    tab_finite (show m ≤ obsCount σ q m from Nat.le_add_right _ _) _
  have ho (y : ℝ) (hy : (m:ℝ) < |y|) : receiveReal σ q m s y = 0 := by
    simp [receiveReal,table,not_le.mpr hy]
  have hd (y : ℝ) (hy : |y| ≤ m) :
      |receiveReal σ q m s y - trial p.σ (profile r) y| ≤ 2*precision m (p.σ+1) (tau q) := by
    let l := obsCount σ q m
    let z := mid l (cell m l y)
    obtain ⟨hz,hz'⟩ := mid_correct (n := l) hm hy
    have hJ : 0 ≤ meshL p.σ m (gridN m) := by
      have := scale_pos p.σ
      have := floor_pos p.σ m
      have := p.hs
      unfold meshL B
      positivity
    have h2 := (approx_lip hm p.hs (gridN m) r hz hy).trans (mul_le_mul_of_nonneg_left hz' hJ)
    have h3 := pointQ_ok hp (half_pos (qPrecision_pos hp q m)) (gridN m) s z
    rw [Rat.cast_div,Rat.cast_ofNat,qPrecision_eq,hs,← fixed_prefix hrs] at h3
    have h4 := (uniform_receiver hm hN p.hs r hy).trans hc.obs
    rw [receiveReal,table,if_pos hy]
    apply (abs_sub_le _ (approx p.σ (gridN m) r z) _).trans
    refine (add_le_add h3 ((abs_sub_le _ (approx p.σ (gridN m) r y) _).trans
      (add_le_add h2 h4))).trans ?_
    change meshL p.σ m (gridN m) * mesh l ≤ _ at h1
    change precision (m:ℝ) (p.σ+1) (tau q)/2 + (meshL p.σ m (gridN m) * (mesh l / 2) + precision m (p.σ+1) (tau q)) ≤ _
    linarith only [h1]
  have hu : 2*precision m (p.σ+1) (tau q) ≤ 1 := by
    have := p.hs
    unfold precision
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [tau_bound q,tau_pos q,Nat.cast_nonneg (α := ℝ) m]
  have hg (y : ℝ) : |receiveReal σ q m s y| ≤ 2*|y|+2*(p.σ+1)+1 := by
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

theorem complete_grid (p : Parameters) {k σ : ℚ} (hk : (k:ℝ) = p.k) (hs : (σ:ℝ) = p.σ)
    {q m : ℕ} (hc : p.orderedModel.Checks q m) {r s : Bits}
    (hrs : rank r (2*(gridN m)^2) = rank s (2*(gridN m)^2)) :
    p.orderedModel.Evaluation q m r (gridScore k σ q m s)
      (signalReal p k σ q m s) (receiveReal σ q m s) :=
  computed_evaluation p hk hs hc (state_mesh p.orderedModel hc) (Nat.le_add_right _ _)
    (entriesQ σ q m s) hrs (computed_obs p hs hc hrs)
end Wits.Gaussian.Quad

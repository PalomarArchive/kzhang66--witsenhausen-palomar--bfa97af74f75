/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.AnalysisBase

@[expose] public section
/- Appendix E. Direct proof with suprema. No differentiability of T
   and no attainment of a supremum are needed for these statements. -/
open Set Filter Topology
noncomputable section
namespace Wits.Ramp

def values (T : ℝ → ℝ) (L x : ℝ) := (fun y => T y - L*(y-x)) '' Ici x
def S (T : ℝ → ℝ) (L x : ℝ) := sSup (values T L x)

structure Target (T : ℝ → ℝ) (σ : ℝ) : Prop where
  inc : StrictMono T
  growth : ∀ y, |T y| ≤ 2 * |y|+2*σ
  right : ∀ x, Tendsto T (𝓝[>] x) (𝓝 (T x))

variable {T : ℝ → ℝ} {σ L x y : ℝ}
namespace Target

theorem major (h : Target T σ) (hx : x ≤ y) :
    T y ≤ 2 * |x|+2*σ+2*(y-x) := by
  have ha := abs_add_le x (y-x)
  rw [add_sub_cancel,abs_of_nonneg (sub_nonneg.mpr hx)] at ha
  linarith [le_abs_self (T y),h.growth y]

theorem bound (h : Target T σ) (hL : 2 < L) (x : ℝ) :
    2 * |x|+2*σ ∈ upperBounds (values T L x) := by
  rintro _ ⟨y,hy,rfl⟩
  change x ≤ y at hy
  change T y-L*(y-x) ≤ _
  nlinarith [h.major hy]

theorem candidate (h : Target T σ) (hL : 2 < L) (hxy : x ≤ y) :
    T y-L*(y-x) ≤ S T L x :=
  le_csSup (show BddAbove (values T L x) from ⟨_,h.bound hL x⟩) ⟨y,hxy,rfl⟩

theorem base (h : Target T σ) (hL : 2 < L) (x : ℝ) : T x ≤ S T L x := by
  simpa using h.candidate hL (le_refl x)

theorem upper {b : ℝ} (hh : ∀ y, x ≤ y → T y-L*(y-x) ≤ b) : S T L x ≤ b := by
  apply csSup_le (show (values T L x).Nonempty from ⟨_,x,mem_Ici.mpr le_rfl,rfl⟩)
  rintro _ ⟨y,hy,rfl⟩
  exact hh y hy

theorem envelope (h : Target T σ) (hL : 2 < L) (x : ℝ) :
    |S T L x| ≤ 2 * |x|+2*σ := by
  refine abs_le.mpr ⟨(abs_le.mp (h.growth x)).1.trans (h.base hL x),?_⟩
  exact csSup_le (show (values T L x).Nonempty from ⟨_,x,mem_Ici.mpr le_rfl,rfl⟩) (h.bound hL x)

theorem mono (h : Target T σ) (hL : 2 < L) : Monotone (S T L) := by
  intro x y hxy
  apply upper
  intro z hxz
  rcases le_total z y with hz|hz
  · nlinarith [h.inc.monotone hz,h.base hL y]
  · nlinarith [h.candidate hL hz]

theorem slope (h : Target T σ) (hL : 2 < L) (hxy : x ≤ y) :
    S T L y ≤ S T L x + L*(y-x) := by
  apply upper
  intro z hyz
  linarith [h.candidate hL (hxy.trans hyz)]

theorem lipschitz (h : Target T σ) (hL : 2 < L) (x y : ℝ) :
    |S T L y - S T L x| ≤ L * |y-x| := by
  rcases le_total x y with hxy|hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.mono hL hxy)),abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith [h.slope hL hxy]
  · rw [abs_of_nonpos (sub_nonpos.mpr (h.mono hL hxy)),abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith [h.slope hL hxy]

theorem linear (h : Target T σ) (hL : 2 < L) (hxy : x ≤ y) (hg : T y < S T L x) :
    S T L y = S T L x + L*(y-x) := by
  apply le_antisymm (h.slope hL hxy)
  have he : S T L x ≤ S T L y - L*(y-x) := by
    by_contra! hh
    have hm : S T L x ≤ max (T y) (S T L y - L*(y-x)) := by
      apply upper
      intro z hz
      rcases le_total z y with hzy|hzy
      · exact le_max_of_le_left (by nlinarith [h.inc.monotone hzy])
      · exact le_max_of_le_right (by linarith [h.candidate hL hzy])
    exact (not_le_of_gt (max_lt hg hh)) hm
  linarith

theorem linear_right (h : Target T σ) (hL : 2 < L) (hg : T x < S T L x) :
    ∃ u > x, ∀ y ∈ Icc x u, S T L y = S T L x + L*(y-x) := by
  obtain ⟨u,hu,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ((h.right x).eventually_lt_const hg)
  refine ⟨u,hu,fun y hy => ?_⟩
  rcases hy.1.eq_or_lt with hxy|hxy
  · simp [hxy]
  exact h.linear hL hxy.le (he ⟨hxy,hy.2⟩)

theorem strict (h : Target T σ) (hL : 2 < L) : StrictMono (S T L) := by
  intro x y hxy
  rcases (h.base hL x).eq_or_lt with he|he
  · exact he.symm.trans_lt ((h.inc hxy).trans_le (h.base hL y))
  obtain ⟨u,hu,hr⟩ := h.linear_right hL he
  have hx : x < min u y := lt_min hu hxy
  have he' := hr (min u y) ⟨hx.le,min_le_left _ _⟩
  exact lt_of_lt_of_le (by nlinarith : S T L x < S T L (min u y)) (h.mono hL (min_le_right _ _))

theorem down (h : Target T σ) {M : ℝ} (hL : 2 < L) (hM : L ≤ M) (x : ℝ) :
    S T M x ≤ S T L x := by
  apply upper
  intro y hy
  nlinarith [h.candidate hL hy]

theorem limiting (h : Target T σ) (x : ℝ) :
    Tendsto (fun L => S T L x) atTop (𝓝 (T x)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop (2:ℝ)] with L hL
    exact hb.trans_le (h.base hL x)
  · intro b hb
    obtain ⟨c,hc,hcb⟩ := exists_between hb
    obtain ⟨u,hu,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ((h.right x).eventually_lt_const hc)
    change x < u at hu
    have ht : T u < c := he ⟨hu,le_rfl⟩
    filter_upwards [eventually_gt_atTop (2:ℝ),
      eventually_gt_atTop (2+(2 * |x|+2*σ-c)/(u-x))] with L hL hq
    apply lt_of_le_of_lt _ hcb
    apply upper
    intro z hz
    rcases le_total z u with hzu|hzu
    · nlinarith [h.inc.monotone hzu]
    · have hg := (div_lt_iff₀ (sub_pos.mpr hu)).mp
        (show (2 * |x|+2*σ-c)/(u-x) < L-2 by linarith)
      nlinarith [h.major hz]

theorem gain_forward {U : ℝ → ℝ} {L : ℝ}
    (h : ∀ x y, |U x-U y| ≤ (L-1) * |x-y|) (x y : ℝ) :
    |(U x-x)-(U y-y)| ≤ L * |x-y| := by
  rw [show U x-x-(U y-y) = (U x-U y)-(x-y) by ring]
  linarith [abs_sub (U x-U y) (x-y),h x y]

theorem gain_backward {U : ℝ → ℝ} {L : ℝ}
    (h : ∀ x y, |(U x-x)-(U y-y)| ≤ L * |x-y|) (x y : ℝ) :
    |U x-U y| ≤ (L+1) * |x-y| := by
  have q := abs_add_le ((U x-x)-(U y-y)) (x-y)
  rw [show U x-x-(U y-y)+(x-y) = U x-U y by ring] at q
  linarith [h x y]
end Target
end Wits.Ramp

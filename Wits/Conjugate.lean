/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Compactness

@[expose] public section
/- Geometry of the conjugate. The biconjugate is defined directly
   as the supremum over all supporting affine minorants. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Dual
set_option maxHeartbeats 700000
variable {K : ℝ} {R T : ℝ → ℝ}
def H (K : ℝ) (R : ℝ → ℝ) (v : ℝ) := K*v^2+R v
def Phi (K : ℝ) (R : ℝ → ℝ) (x : ℝ) :=
  sSup (range (fun v => x*v-H K R v/(2*K)))
def line (K : ℝ) (R : ℝ → ℝ) (x v : ℝ) :=
  2*K*(x*v-Phi K R x)
def bic (K : ℝ) (R : ℝ → ℝ) (v : ℝ) :=
  sSup (range (fun x => line K R x v))

theorem max_eq {x a : ℝ} (hk : 0 < K) (h : Opt K R x a) :
    Phi K R x = x*a-H K R a/(2*K) := by
  apply IsGreatest.csSup_eq
  refine ⟨mem_range_self _,?_⟩
  rintro _ ⟨v,rfl⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2*K by positivity)
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)]
  unfold H
  linarith [support_line h v]

theorem dual_le (hk : 0 < K) (ht : ∀ x, Opt K R x (T x)) (x v : ℝ) :
    line K R x v ≤ H K R v := by
  rw [line,max_eq hk (ht x)]
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity)]
  unfold H
  linarith [support_line (ht x) v]

theorem dual_chain (hk : 0 < K) (ht : ∀ x, Opt K R x (T x)) (x v : ℝ) :
    line K R x v ≤ bic K R v ∧ bic K R v ≤ H K R v := by
  let f := fun z => line K R z v
  have h : ∀ b ∈ range f, b ≤ H K R v := by
    rintro b ⟨t,rfl⟩
    exact dual_le hk ht _ _
  exact ⟨le_csSup ⟨H K R v,h⟩ (mem_range_self x),csSup_le (range_nonempty f) h⟩

theorem active_line {x a : ℝ} (hk : 0 < K) (h : Opt K R x a) : line K R x a = H K R a := by
  rw [line,max_eq hk h,sub_sub_cancel,mul_div_cancel₀ _ (by positivity)]

theorem contact {x a : ℝ} (hk : 0 < K) (ht : ∀ x, Opt K R x (T x)) (h : Opt K R x a) :
    bic K R a = H K R a := by
  obtain ⟨h₁,h₂⟩ := dual_chain hk ht x a
  exact le_antisymm h₂ ((active_line hk h).ge.trans h₁)

theorem active_chord {x a b : ℝ} (hk : 0 < K) (ht : ∀ x, Opt K R x (T x))
    (ha : Opt K R x a) (hb : Opt K R x b) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    let v := (1-t)*a+t*b
    bic K R v = (1-t)*H K R a + t*H K R b ∧
    row K R x v-row K R x a = H K R v-bic K R v := by
  let v := (1-t)*a+t*b
  have hy (y : ℝ) : line K R y v = (1-t)*line K R y a + t*line K R y b := by
    unfold v line;ring
  have he : bic K R v = (1-t)*H K R a + t*H K R b := by
    apply le_antisymm
    · apply csSup_le (range_nonempty _)
      rintro _ ⟨y,rfl⟩
      change line K R y v ≤ _
      rw [hy]
      exact add_le_add (mul_le_mul_of_nonneg_left (dual_le hk ht _ _) (sub_nonneg.mpr h₁))
        (mul_le_mul_of_nonneg_left (dual_le hk ht _ _) h₀)
    · have h := (dual_chain hk ht x v).1
      rwa [hy,active_line hk ha,active_line hk hb] at h
  exact ⟨he, (chord_gap ha hb (t := t) rfl).trans (congrArg (H K R v - ·) he.symm)⟩

theorem slopes (hk : 0 < K) (ht : ∀ x, Opt K R x (T x)) {x y : ℝ} (hxy : x < y) :
    T x ≤ slope (Phi K R) x y ∧ slope (Phi K R) x y ≤ T y := by
  have h1 := dual_le hk ht y (T x)
  have h2 := dual_le hk ht x (T y)
  rw [← active_line hk (ht x)] at h1
  rw [← active_line hk (ht y)] at h2
  unfold line at h1 h2
  have h3 := le_of_mul_le_mul_left h1 (by positivity)
  have h4 := le_of_mul_le_mul_left h2 (by positivity)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy),div_le_iff₀ (sub_pos.mpr hxy)]
  constructor <;> linarith

theorem right_derivative (hk : 0 < K) (hc : Continuous R) (ht : ∀ x, Last K R x (T x)) (x : ℝ) :
    HasDerivWithinAt (Phi K R) (T x) (Ioi x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have h := right_continuous hk hc ht x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (slopes hk (fun z => (ht z).1) (show x < y from hy)).1
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (slopes hk (fun z => (ht z).1) (show x < y from hy)).2

theorem jump_chord (hk : 0 < K) (hc : Continuous R) (ht : ∀ x, Last K R x (T x)) (x : ℝ)
    (v : ℝ) (hv : v ∈ Icc (sSup (T '' Iio x)) (T x)) :
    let a := sSup (T '' Iio x)
    let b := T x
    (∃ t ∈ Icc (0:ℝ) 1, v = (1-t)*a+t*b ∧ bic K R v = (1-t)*H K R a+t*H K R b) ∧
    row K R x v-row K R x b = H K R v-bic K R v := by
  let a := sSup (T '' Iio x)
  have ha : Opt K R x a := (least_trace hk hc (fun z => (ht z).1) x).1
  have hb := (ht x).1
  have h : ∃ t ∈ Icc (0:ℝ) 1, v = (1-t)*a+t*T x := by
    have hu : a ≤ v := hv.1
    rcases (hu.trans hv.2).eq_or_lt with he|he
    · exact ⟨0,by simp,by linarith [hv.2]⟩
    have hp := sub_pos.mpr he
    refine ⟨(v-a)/(T x-a),⟨div_nonneg (sub_nonneg.mpr hu) hp.le,
      (div_le_one hp).mpr (by linarith [hv.2])⟩,?_⟩
    field_simp
    ring
  obtain ⟨t,hh,he⟩ := h
  obtain ⟨h1,h2⟩ := active_chord hk (fun z => (ht z).1) ha hb hh.1 hh.2
  rw [← he] at h1 h2
  exact ⟨⟨t,hh,he,h1⟩, by rw [le_antisymm (hb a) (ha _ )];exact h2⟩
end Wits.Dual

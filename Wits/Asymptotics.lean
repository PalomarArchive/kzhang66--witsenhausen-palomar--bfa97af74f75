/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.AnalysisBase

@[expose] public section
/- Appendix S15. All limits below are ordinary sequence limits, so the
   assertions can be applied on arbitrary joint parameter sequences. -/
open Filter Topology Set
noncomputable section
namespace Wits.Broad
set_option maxHeartbeats 550000

theorem overlap_point (u v h : ℝ) : (u-v)^2/2 ≤ (u-h)^2+(v-h)^2 := by
  nlinarith [sq_nonneg (u+v-2*h)]

theorem separate {R S t δ d b q Q : ℝ} (hδ : 0 ≤ δ) (hQ : 0 ≤ q)
    (hr : R ≤ b) (hs : S ≤ b) (ho : t^2*Q ≤ R+S)
    (hl : 2*b < δ^2*q) (hm : t ≤ d → q ≤ Q) : t < δ ∨ d < t := by
  by_contra! hn
  have h := mul_le_mul (pow_le_pow_left₀ hδ hn.1 2) (hm hn.2) hQ (sq_nonneg _)
  linarith

theorem near_trans {v w u δ d : ℝ} (hl : 2*δ ≤ d) (h : |v-w| < δ) (g : |w-u| < δ)
    (hs : |v-u| < δ ∨ d < |v-u|) : |v-u| < δ := by
  rcases hs with h'|h'
  · exact h'
  have q := abs_add_le (v-w) (w-u)
  rw [sub_add_sub_cancel] at q
  linarith

theorem layer_integral (d V : ℝ) (hd : 0 < d) :
    (∫ t in (0:ℝ)..d/2, 2*t*(1-2*t*(d⁻¹+V))) = d^2/12-d^3*V/6 := by
  let f := fun t : ℝ => t^2-4/3*t^3*(d⁻¹+V)
  have h (x : ℝ) : HasDerivAt f (2*x*(1-2*x*(d⁻¹+V))) x := by
    unfold f
    convert ((hasDerivAt_id' x).pow 2).sub
      ((((hasDerivAt_id' x).pow 3).const_mul (4/3)).mul_const (d⁻¹+V)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f)
    (fun x _ => h x) (by apply Continuous.intervalIntegrable; fun_prop)]
  unfold f
  field_simp
  ring

theorem stage_leading (A B L U : ℕ → ℝ)
    (l : Tendsto L atTop (𝓝 (4/3))) (u : Tendsto U atTop (𝓝 (4/3)))
    (ha : ∀ n, L n ≤ A n) (hb : ∀ n, 0 ≤ B n) (hu : ∀ n, A n+B n ≤ U n) :
    Tendsto (fun n => A n+B n) atTop (𝓝 (4/3)) ∧ Tendsto A atTop (𝓝 (4/3)) ∧
    Tendsto B atTop (𝓝 0) := by
  have hA := tendsto_of_tendsto_of_tendsto_of_le_of_le l u (f := A) ha
    (fun n => by linarith [hu n,hb n])
  have hJ := tendsto_of_tendsto_of_tendsto_of_le_of_le l u (f := fun n => A n+B n)
    (fun n => by change L n ≤ A n+B n; linarith [ha n,hb n]) hu
  exact ⟨hJ,hA,by simpa using hJ.sub hA⟩

theorem trimmed_penalty {d ε u z z' : ℝ} (hd : 0 ≤ d) (hε : 0 ≤ ε) (h : d ≤ |z-z'|)
    (hi : |u-z| ≤ d/2-ε) :
    2*d*ε ≤ (u-z')^2-(u-z)^2 := by
  have he := abs_add_le (z-u) (u-z')
  rw [sub_add_sub_cancel,abs_sub_comm z u] at he
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ d/2+ε) (show d/2+ε ≤ |u-z'| by linarith) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h1 h2
  linarith

theorem packing_constant (c : ℝ) : c/6 ≤ 2*Real.exp (c/4)/(3*Real.exp 1) := by
  have h := Real.add_one_le_exp (c/4-1)
  rw [Real.exp_sub] at h
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have g := (le_div_iff₀ (Real.exp_pos 1)).mp h
  linarith

theorem packing_reduce {b c r s l h : ℝ} (hb : 0 < b)
    (hl : 6*r ≤ b*(b/2-l)) (hh : 6*s ≤ b*(b/2-h))
    (hr : 2*Real.exp (c/4)/(3*Real.exp 1) ≤ r+s) :
    l+h ≤ b-c/b := by
  have hg := (packing_constant c).trans hr
  rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ hb]
  linarith

def mainTerm (C D : ℝ) := (16*D+4*Real.log D+C)/12

theorem main_shift (C t : ℝ) (D : ℕ → ℝ) (hd : Tendsto D atTop atTop) :
    Tendsto (fun n => mainTerm C (D n+t/2) - mainTerm C (D n)) atTop (𝓝 (2/3*t)) := by
  have h : Tendsto (fun n => 1+(t/2)/D n) atTop (𝓝 1) := by
    simpa using (hd.const_div_atTop (t/2)).const_add 1
  have hg := (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp h
  have hl : Tendsto (fun n => 2/3*t + Real.log (1+(t/2)/D n)/3) atTop (𝓝 (2/3*t)) := by
    simpa [Function.comp_def] using (hg.div_const 3).const_add (2/3*t)
  apply hl.congr'
  filter_upwards [hd.eventually (eventually_gt_atTop (max 0 (-(t/2))))] with n hn
  have hp : 0 < D n := (le_max_left _ _).trans_lt hn
  have hs : 0 < D n + t/2 := by linarith [(le_max_right _ _).trans_lt hn]
  rw [show 1+t/2/D n = (D n+t/2)/D n by field_simp <;> ring,Real.log_div hs.ne' hp.ne']
  unfold mainTerm
  ring

/-- Identification of the two coefficients from (3.4).
    Write t = -log λ. V(t,n) is the optimum divided by λK, A the first
    squared action, and B the second stage risk divided by K. -/
theorem split_from_expansion (V : ℝ → ℕ → ℝ) (A B D : ℕ → ℝ) (C : ℝ)
    (hD : Tendsto D atTop atTop)
    (hV : ∀ t, Tendsto (fun n => V t n - mainTerm C (D n+t/2)) atTop (𝓝 (2/3)))
    (hnear : Tendsto (fun n => A n+B n - V 0 n) atTop (𝓝 0))
    (hfeas : ∀ t n, V t n ≤ A n + Real.exp t * B n) :
    Tendsto B atTop (𝓝 (2/3)) ∧
    Tendsto (fun n => A n-mainTerm C (D n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => V 0 n - mainTerm C (D n)) atTop (𝓝 (2/3)) := by simpa using hV 0
  have hj : Tendsto (fun n => A n+B n - mainTerm C (D n)) atTop (𝓝 (2/3)) := by
    simpa only [zero_add,sub_add_sub_cancel] using hnear.add h0
  have hlim (t : ℝ) : Tendsto (fun n => V t n - (A n+B n)) atTop (𝓝 (2/3*t)) := by
    have hh := ((hV t).add (main_shift C t D hD)).sub hj
    convert hh using 1
    · ext n; ring
    · ring
  have slope : Tendsto (fun t : ℝ => (Real.exp t-1)/t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using (Real.hasDerivAt_exp 0).tendsto_slope_zero
  have hB : Tendsto B atTop (𝓝 (2/3)) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have he : ∀ᶠ t : ℝ in 𝓝[>] 0, (Real.exp t-1)/t*a < 2/3 := by
        have hh := (slope.mono_left (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => ne_of_gt h))).mul_const a
        exact hh.eventually_lt_const (by simpa using ha)
      obtain ⟨t,ht,he'⟩ := (Filter.Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin) he).exists
      change 0 < t at ht
      rw [div_mul_eq_mul_div,div_lt_iff₀ ht] at he'
      filter_upwards [(hlim t).eventually_const_lt he'] with n hn
      by_contra! h
      linarith [hfeas t n,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht.le))]
    · intro a ha
      have he : ∀ᶠ t : ℝ in 𝓝[<] 0, 2/3 < (Real.exp t-1)/t*a := by
        have hh := (slope.mono_left (nhdsWithin_mono _ (show Iio (0:ℝ) ⊆ {0}ᶜ from fun _ h => ne_of_lt h))).mul_const a
        exact hh.eventually_const_lt (by simpa using ha)
      obtain ⟨t,ht,he'⟩ := (Filter.Eventually.and (show ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 from self_mem_nhdsWithin) he).exists
      change t < 0 at ht
      rw [div_mul_eq_mul_div,lt_div_iff_of_neg ht] at he'
      filter_upwards [(hlim t).eventually_const_lt he'] with n hn
      by_contra! h
      linarith [hfeas t n,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ht.le))]
  refine ⟨hB,?_⟩
  convert hj.sub hB using 1
  · ext n; ring
  · ring

end Wits.Broad

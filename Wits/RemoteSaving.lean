/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RemoteError

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
variable {p : Parameters} {T h : ℝ → ℝ} {r b t w : ℝ}
def score (p : Parameters) (T h : ℝ → ℝ) (x : ℝ) :=
  row (p.k^2) (R h) x (T x)
def recordValue (p : Parameters) (T h : ℝ → ℝ) (x : ℝ) :=
  score p T h x - p.k^2*(rate p)^2*x^2

theorem record_line (hp : Policy p T h) (_hr : 0 ≤ r)
    (hs : 2*p.σ ≤ slope (rate p)*r)
    (hrec : ∀ x ∈ Icc (0:ℝ) r, recordValue p T h x ≤ recordValue p T h r)
    (x : ℝ) (hx : x < r) :
    T x ≤ slope (rate p)*(r+max x 0) := by
  rcases le_total x 0 with hn|hn
  · rw [max_eq_right hn,add_zero]
    exact ((mono_choice p.Kpos hp.opt hn).trans (le_abs_self _)).trans
      ((hp.sig 0).trans (by simpa using hs))
  rw [max_eq_left hn]
  have h1 := hp.opt r (T x)
  have h2 := hrec x ⟨hn,hx.le⟩
  unfold recordValue score row at *
  apply le_of_mul_le_mul_left _ (mul_pos p.Kpos (sub_pos.mpr hx))
  unfold slope
  linarith only [h1,h2]

theorem record_compare (hp : Policy p T h) (hk : p.k ≤ 0.21)
    (hg : Design (rate p) b t) (hw : 0 < w) (hw' : w < 1)
    (hr : 0 ≤ r) (hs : 2*p.σ ≤ slope (rate p)*r)
    (hrec : ∀ x ∈ Icc (0:ℝ) r, recordValue p T h x ≤ recordValue p T h r)
    (hv : 0 ≤ recordValue p T h r)
    (hgain : 1 ≤ p.k^2*((rate p-window (rate p))^2-(target (rate p)-1)^2)*r^2) :
    p.source.real (Ico r (r+1)) ≤ Real.exp (-(w*t)*r^2/2) *
      ∫ a, charge p * budget p w a ∂p.source.prod noise := by
  let v := target (rate p)*r
  rw [← integral_const_mul]
  apply replace_test hp (replace_meas hp.adm.sig r v) (replace_meas hp.adm.recv (b*r) v)
    (((budget_int p hw').const_mul (charge p)).const_mul _)
  rintro ⟨x,z⟩
  have hA : 0 ≤ account p T h r (x,z) := by
    unfold account;split
    · exact add_nonneg (by positivity) (R_nn _ _)
    exact p.energy_nn _ _ _
  have hB : 0 ≤ Real.exp (-(w*t)*r^2/2) * (charge p * budget p w (x,z)) :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (charge_pos p).le (budget_nn ..))
  rcases le_or_gt (t*r^2) (rate p*x^2+z^2) with he|he
  · exact ((large_input hp hk hg hr he).trans (pay_large p hw he)).trans
      (le_add_of_nonneg_left hA)
  apply le_trans _ (le_add_of_nonneg_right hB)
  rcases le_or_gt r x with hx|hx
  · obtain ⟨hx',hz⟩ := high_side hg hr hx he
    have hh : p.k^2*(rate p)^2*r^2 ≤ p.k^2*(T x-r)^2+R h (T x) :=
      (sub_nonneg.mp hv).trans (hp.opt r (T x))
    have h1 := local_gain hg p.Kpos hr hx hx' (R_nn h (T x)) hh
    simp only [energy,squareErr,replace,account,row,if_pos hx,if_pos hz.le,v,sub_self,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
    exact (add_le_add le_rfl ((award_range r x).2.trans hgain)).trans h1
  have hz : ¬ b*r ≤ T x+z := by
    intro h0
    exact (not_le.mpr he) (low_side hg hr (h0.trans (add_le_add
      (record_line hp hr hs hrec x hx) le_rfl)))
  have hn : x ∉ Ico r (r+1) := fun h0 => (not_le.mpr hx) h0.1
  simp only [energy,squareErr,replace,account,if_neg (not_le.mpr hx),if_neg hz,award,
    indicator_of_notMem hn,add_zero]
  exact le_rfl
end Wits.Gaussian.Remote

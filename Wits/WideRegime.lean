/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideGood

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

structure Regime (P : ℕ → Parameters) (A : ℕ → ℝ) : Prop where
  large : Tendsto A atTop atTop
  parameter : ∀ᶠ n in atTop, K (A n) = (P n).k^2
  spread : Tendsto (fun n => (P n).σ/A n) atTop atTop

structure Competitive (P : ℕ → Parameters) (A : ℕ → ℝ) (U H : ℕ → ℝ → ℝ) : Prop
    extends Regime P A where
  adm : ∀ n, Admissible (P n).source (U n) (H n)
  cap : upperAt (fun n => amount (P n) (U n) (H n) (A n)) (4/3)

def expect (e : ℝ → ℝ) (F : ℝ × ℝ → ℝ) := ∫ x, F (x,e x) ∂noise
def target (F : ℝ × ℝ → ℝ) := area F 0/4
def errors (P : ℕ → Parameters) (A : ℕ → ℝ) (U : ℕ → ℝ → ℝ) (n : ℕ) :=
  move (P n) (U n) (A n)

theorem upper_of_tendsto {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 x)) : upperAt f x :=
  fun _ hr => h.eventually (gt_mem_nhds hr)

theorem error_meas (hp : Competitive P A U H) (n : ℕ) : Measurable (errors P A U n) :=
  move_meas (hp.adm n).sig _ _

theorem capped (hp : Competitive P A U H) (hf : Test F B) :
    upperAt (fun n => expect (errors P A U n) F) (target F) := by
  let G := fun n => good (P n) (U n) (A n)
  have hs : ∀ᶠ n in atTop, apart ((P n).σ/A n) (1/A n^2) (spacing (A n)) (G n) (errors P A U n) :=
    (hp.large.eventually good_apart).mono (fun n hn => hn _ _ _ (hp.adm n))
  have ha := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hp.large
  have h := dominates hs (fun n => good_meas (hp.adm n) _) (error_meas hp) hp.spread
    (ha.const_div_atTop 1) (spacing_limit.comp hp.large) hf
  intro r hr
  obtain ⟨u,hu,hv⟩ := exists_between hr
  filter_upwards [hp.large.eventually (eventually_gt_atTop 0),hp.parameter,
    hp.cap 2 (by norm_num),h u hu,(ha.const_div_atTop B).eventually
      (gt_mem_nhds (sub_pos.mpr hv))] with n hn hk hc hh hb
  have hB := hf.bound
  have he := discard (hp.adm n) hn hk hf
  have hx := mul_le_mul_of_nonneg_left hc.le (by positivity : 0 ≤ B/(2*A n^2))
  rw [show B/(2*A n^2)*2 = B/A n^2 by ring] at hx
  change B/A n^2 < r-u at hb
  exact he.trans_lt ((add_lt_add hh (hx.trans_lt hb)).trans_eq (by ring))

end Wits.Gaussian.Wide

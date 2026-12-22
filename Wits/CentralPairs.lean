/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CentralChord
public import Wits.RemoteTheorem

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Central
open Parameters
set_option maxHeartbeats 2300000
open Dual Remote Trace
variable {p : Parameters} {T : ℝ → ℝ} {x y g : ℝ}

def small (T : ℝ → ℝ) (g x y : ℝ) : Prop :=
  ∀ c ∈ Ioc x y, T c-leftSignal T c ≤ g

theorem basic_pair (ht : T ∈ p.canonical) (hk : 0.03992 ≤ p.k^2)
    (hxy : x < y) (hj : small T g x y) :
    let h := p.fit T
    let d := T y-T x
    let r := (R h (T x)+R h (T y))/2
    let I := ∫ u in T x..T y, R h u
    0 < d ∧ 0 ≤ r ∧ 0 ≤ I ∧ d-2*Real.sqrt r ≤ Real.sqrt (d*I) ∧
    (1-0.175*g^2)*I ≤ d*(r+p.k^2*d^2/6) ∧
    r+p.k^2*(d-(y-x))^2/4 ≤ (Remote.score p T h x+Remote.score p T h y)/2 := by
  obtain ⟨_,_,_,hm,_,_,_,_,hct,_⟩ := p.lemma_2_2 ht.1 ht.2.1 ht.2.2
  have hp := canonical_policy ht
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  have hC : 0 ≤ 2*p.σ := by have := p.hs;positivity
  have hs (v) : supports (p.source.map T) (T v) := by
    refine (trace_support ?_ hm.monotone ht.2.2 v).2
    intro a b hab hz
    have hz' := gaussianReal_absolutelyContinuous' 0 p.Vpos hz
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz'
    exact not_le_of_gt (sub_pos.mpr hab) hz'
  have hg : ∀ l w, T x ≤ l → w ≤ T y → boundedGap (p.source.map T) l w → w-l ≤ g := by
    intro l w hl hw hgap
    obtain ⟨hlw,c,rfl,rfl⟩ := (p.signal_gaps ht.1 ht.2.1 ht.2.2 l w).mp hgap
    exact hj c ⟨hm.lt_iff_lt.mp (hl.trans_lt hlw),hm.le_iff_le.mp hw⟩
  have hab := hm hxy
  refine ⟨sub_pos.mpr hab,div_nonneg (add_nonneg (R_nn _ _) (R_nn _ _)) (by norm_num),
    intervalIntegral.integral_nonneg_of_forall hab.le (R_nn _),
    response hc hC hp.recv hab,integrate_chord hab (hs x) (hs y) hg hk hp.opt hct hc hC hp.recv,?_⟩
  dsimp only [Remote.score,row]
  linarith only [pair_effort (sq_nonneg p.k) x (T x) (y-x) (T y-T x)]

theorem full_pair (ht : T ∈ p.canonical) (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (x : ℝ) (hj : small T 1 x (x+5.4)) :
    0.274 ≤ (Remote.score p T (p.fit T) x+Remote.score p T (p.fit T) (x+5.4))/2 := by
  obtain ⟨h1,h2⟩ := rect_weights hk hk'
  obtain ⟨hd,hr,hi,he,hg,hl⟩ := basic_pair ht (by linarith) (by linarith : x < x+5.4) hj
  rw [add_sub_cancel_left] at hl
  exact (central_pair hd hr hi he (by convert hg using 2;norm_num) h1.le h2.le).trans hl

theorem side_pair (ht : T ∈ p.canonical) (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (hxy : x < y) (hdist : y-x ≤ 6) (hj : small T (1/2) x y) :
    0.0081*(y-x)^2 ≤ (Remote.score p T (p.fit T) x+Remote.score p T (p.fit T) y)/2 := by
  obtain ⟨h1,h2⟩ := rect_weights hk hk'
  obtain ⟨hd,hr,hi,he,hg,hl⟩ := basic_pair ht (by linarith) hxy hj
  exact (half_pair hd hr hi hdist he (by convert hg using 2;norm_num) h1.le h2.le).trans hl

theorem pair_equation (ht : T ∈ p.canonical) (hk : 0.03992 ≤ p.k^2)
    (hxy : x < y) (hg : 0 ≤ g) (hg' : g ≤ 1) (hj : small T g x y) :
    let d := T y-T x
    let r := (R (p.fit T) (T x)+R (p.fit T) (T y))/2
    1 ≤ 2*Real.sqrt r/d+Real.sqrt ((r+p.k^2*d^2/6)/(1-0.175*g^2)) := by
  obtain ⟨hd,hr,hi,he,hgap,_⟩ := basic_pair ht hk hxy hj
  have ha : 0 < 1-0.175*g^2 := by nlinarith
  dsimp only
  have h1 := (le_div_iff₀' ha).mpr hgap
  have h2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 hd.le)
  rw [show ∀ u v d : ℝ, d*(d*u/v) = d^2*(u/v) by intros;ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hd.le] at h2
  rw [add_comm,← sub_le_iff_le_add',le_div_iff₀ hd]
  linarith only [he,h2]

end Wits.Gaussian.Central

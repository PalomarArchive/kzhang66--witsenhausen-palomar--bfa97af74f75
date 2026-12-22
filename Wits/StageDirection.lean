/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageWindow

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Stage
open Parameters TableBound Transfer Wide
set_option maxHeartbeats 1050000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}
variable {c s l o α ρ β R₀ : ℝ}
open Real (exp log arctan)
variable {f g : ℝ → ℝ}

def inside (a η d ρ : ℝ) := ∀ z ∈ Ioc (d/2-ρ) (d/2+ρ),
  0 < z ∧ z-d ≤ 0 ∧ z ∉ away a η ∧ z-d ∉ away a η

theorem loss_at (h : ℝ → ℝ) (u v a η z : ℝ) (hz : z ∉ away a η) (hz' : z-(v-u) ∉ away a η) :
    clash (v-u) z ≤ charge h a η u z*bell z +
      charge h a η v (z-(v-u))*bell (z-(v-u)) := by
  have he := Wits.Tail.weighted_split (Resolution.bell_pos z)
    (Resolution.bell_pos (z-(v-u))) u v (h (u+z))
  have hp := add_pos (Resolution.bell_pos z) (Resolution.bell_pos (z-(v-u)))
  rw [charge,charge,weight_one hz,weight_one hz',mul_one,mul_one,err,err,
    show v+(z-(v-u))=u+z by ring,mul_comm _ (bell z),mul_comm _ (bell (z-(v-u))),he]
  unfold clash
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hp.le (sq_nonneg _)))
  exact le_of_eq (by ring)

theorem directional (hh : Measurable h) (hu : riskFinite h u) (hv : riskFinite h v)
    (hd : 0 < v-u) (hr : 0 < ρ) (hi : inside a η (v-u) ρ) :
    (v-u)*bell ((v-u)/2)*exp (-(ρ^2)/2)*area (v-u) ρ ≤ up h a η u + down h a η v := by
  let d := v-u
  let l := d/2-ρ
  let w := d/2+ρ
  have hw : l ≤ w := by unfold l w;linarith
  have he := err_int hh hu a η
  have hf := err_int hh hv a η
  have hu' : (∫ z in Ioc l w, charge h a η u z*bell z) ≤ up h a η u := by
    rw [← noisewt _ measurableSet_Ioc]
    exact setIntegral_mono_set he.integrableOn (.of_forall (charge_nn _ _ _ _))
      (.of_forall (fun z hz => (hi z hz).1))
  have hv' : (∫ z in Ioc l w, charge h a η v (z-d)*bell (z-d)) ≤ down h a η v := by
    rw [← slide (fun z => charge h a η v z*bell z) hw d,← noisewt _ measurableSet_Ioc]
    apply setIntegral_mono_set hf.integrableOn (.of_forall (charge_nn _ _ _ _))
    filter_upwards with z hz
    have hx := (hi (z+d) (show z+d ∈ Ioc l w from ⟨by linarith [hz.1],by linarith [hz.2]⟩)).2.1
    change z+d-d ≤ 0 at hx
    exact (by linarith : z ≤ 0)
  apply (clash_low hd hr).trans
  apply le_trans _ (add_le_add hu' hv')
  have h1 := (density_int he).integrableOn (s := Ioc l w)
  have h2 := ((density_int hf).comp_sub_right d).integrableOn (s := Ioc l w)
  rw [← integral_add h1 h2]
  exact setIntegral_mono_on (clash_int _ _ _) (h1.add h2) measurableSet_Ioc
    (fun z hz => loss_at _ _ _ _ _ z (hi _ hz).2.2.1 (hi _ hz).2.2.2)

end Wits.Gaussian.Stage

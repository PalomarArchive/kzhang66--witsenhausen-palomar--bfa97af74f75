/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageChoice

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
variable {δ : ℝ} {G : Set ℝ} {C : Finset ℝ}
open Central

def energy (p : Parameters) (S : ℝ → ℝ) := ∫ x, (S x-x)^2 ∂p.source
def riskPart (p : Parameters) (S h : ℝ → ℝ) :=
  (∫ q, squareErr S h q ∂p.source.prod noise)/p.k^2
def far (a η : ℝ) := {q : ℝ × ℝ | q.2 ∈ away a η}
def outsidePart (p : Parameters) (S h : ℝ → ℝ) (a η : ℝ) :=
  (∫ q in far a η, squareErr S h q ∂p.source.prod noise)/p.k^2
def fee (p : Parameters) (S h : ℝ → ℝ) (a t η : ℝ) :=
  energy p S+exp t*(riskPart p S h-outsidePart p S h a η/2)
def paid (S h : ℝ → ℝ) (a η : ℝ) (q : ℝ × ℝ) := charge h a η (S q.1) q.2

theorem split_paid (hp : Admissible p.source S h) (a η : ℝ) :
    Integrable (paid S h a η) (p.source.prod noise) ∧
    (∫ q, paid S h a η q ∂p.source.prod noise) =
      (∫ q, squareErr S h q ∂p.source.prod noise) -
        (∫ q in far a η, squareErr S h q ∂p.source.prod noise)/2 := by
  have hm : MeasurableSet (far a η) := measurable_snd (away_meas a η)
  have he : paid S h a η = fun q => squareErr S h q -
      (far a η).indicator (squareErr S h) q / 2 := by
    ext q
    by_cases hx : q.2 ∈ away a η <;>
      simp [paid,charge,err,squareErr,weight,hx,far] ; ring
  rw [he]
  have hi := hp.est.indicator hm
  exact ⟨hp.est.sub (hi.div_const _),by rw [integral_sub hp.est (hi.div_const _),
    integral_div,integral_indicator hm]⟩

theorem price_formula (hp : Admissible p.source S h) (he : a^2 = log (1/p.k)) (t η : ℝ) :
    let F := billAt S (west h a t η) (east h a t η)
    Integrable F p.source ∧ (∫ x, F x ∂p.source) = fee p S h a t η := by
  intro F
  obtain ⟨hi,hj⟩ := split_paid hp a η
  let f := fun x => ∫ z, paid S h a η (x,z) ∂noise
  have hh : Integrable f p.source := hi.integral_prod_left
  have hf : F =ᵐ[p.source] fun x => (S x-x)^2 + price a t * f x := by
    filter_upwards [hp.est.prod_right_ae] with x hx
    change (x-S x)^2 + (west _ _ _ _ _ + east _ _ _ _ _) =
      (S x-x)^2+price a t*localCost h a η (S x)
    rw [west,east,← mul_add,← (local_split hp.recv (u := S x) hx a η).1,sub_sq_comm]
  have hk := hh.const_mul (price a t)
  refine ⟨(hp.effort.add hk).congr hf.symm,?_⟩
  rw [integral_congr_ae hf,integral_add hp.effort hk,integral_const_mul]
  have hs : (∫ x, f x ∂p.source) = ∫ q, paid S h a η q ∂p.source.prod noise :=
    (integral_prod _ hi).symm
  rw [hs,hj,fee,energy,riskPart,outsidePart,price,Wide.scale p.hk he]
  ring

theorem bill_bound (hp : Admissible p.source S h) (he : a^2 = log (1/p.k))
    (hl : Layout (fair h a t η b) (west h a t η) (east h a t η) α b δ) :
    b^2/12-debit p b δ ≤ fee p S h a t η := by
  obtain ⟨hi,hj⟩ := price_formula hp he t η
  rw [← hj]
  apply integral_cover hl hi
  filter_upwards [hp.est.prod_right_ae] with x hx
  obtain ⟨_,hu,hv,_⟩ := local_split hp.recv (u := S x) hx a η
  exact ⟨add_nonneg (mul_nonneg (price_pos _ _).le hu) (mul_nonneg (price_pos _ _).le hv),
    fun h' => ⟨hx,h'⟩⟩

end Wits.Gaussian.Stage

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpPoint

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}
open Central
variable {i : Bool} {c : jumps T} {C : Finset (jumps T)} {r e b : ℝ}
variable {η t : ℝ} {N : ℕ}

def tailQ (p : Parameters) (N : ℕ) := 2*(Observe.scale p * Observe.coeff p)*(1/2:ℝ)^N
theorem tail_zero (p : Parameters) :
    Tendsto (tailQ p) atTop (𝓝 0) := by
  have hsimpa := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (2*(Observe.scale p*Observe.coeff p))

  simp only [mul_zero,tailQ] at hsimpa
  exact hsimpa
theorem outside (ha : Admissible p.source S (p.fit T)) (ht : T ∈ p.canonical)
    (i : Bool) (N : ℕ) (ht0 : 0 < t) (ht1 : t*Observe.coeff p ≤ 1) :
    t*actionPart p i S (p.fit T) T (p.fit T)-delta p S (p.fit T) ≤
    (∫ x in zone N, debit p T i t x (S x))+tailQ p N*t^2 := by
  obtain ⟨hi,he⟩ := debit_total ha ht i t
  have hc := Observe.coeff_pos p
  have hq := Observe.scale_nn p
  rw [← he,show tailQ p N*t^2 = 2*(Observe.scale p*Observe.coeff p*t^2)*(1/2:ℝ)^N by
    unfold tailQ;ring]
  apply exterior_mass N hi (by positivity)
  intro n
  obtain ⟨g,hg,hn,hp,hs⟩ := shell_pay ht n (mul_pos ht0 hc) ht1 S
  refine ⟨fun x => g x/Observe.coeff p,hg.div_const _,fun x => div_nonneg (hn x) hc.le,?_,?_⟩
  · intro x hx hx'
    rw [le_div_iff₀ hc]
    apply le_trans _ (hp x hx hx')
    unfold debit
    have hh := dist_le_bill ht i (S x) (T x)
    have hd : 0 ≤ dens p x := gaussianPDFReal_nonneg ..
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hd (mul_pos ht0 hc).le)]
  rw [integral_div,div_le_iff₀ hc]
  exact hs.trans_eq (by ring)

def windowQ (p : Parameters) (N : ℕ) := p.maxDensity*(2*span p N)

theorem window_pay (ht : T ∈ p.canonical) (N : ℕ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hb : 0 < b) :
    let f := fun x => dens p x*(b*t*Parameters.window T N t x)
    Integrable f ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x) ≤ b*windowQ p N*t^2 := by
  have hm := (target ht).inc.monotone
  have hi := (Parameters.window_int hm (Nat.cast_nonneg N) t p.source).const_mul (b*t)
  obtain ⟨hi',he'⟩ := to_density hi
  have hh (x : ℝ) (hx : |x| ≤ (N:ℝ)+t) : |T x| ≤ span p N/2 := by
    unfold span
    linarith [(Remote.canonical_policy ht).sig x]
  have hl := p.window_source hm (Nat.cast_nonneg N) ht0.le hh
  refine ⟨hi',fun x => mul_nonneg (gaussianPDFReal_nonneg ..)
    (mul_nonneg (mul_pos hb ht0).le (Parameters.window_nn hm ht0.le _ _)),he'.trans_le ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hl (mul_pos hb ht0).le).trans_eq (by unfold windowQ;ring)

end Wits.Gaussian.Sharp

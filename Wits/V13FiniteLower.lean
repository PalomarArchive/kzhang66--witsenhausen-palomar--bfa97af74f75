/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13FiniteTax
public import Wits.V13FiniteSeparate
public import Wits.V13FiniteIntegrated
public import Wits.V13FiniteTheorem
public import Wits.TraceCheck

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

theorem compare_lower (ha : 0 < a) (ha2 : 16 ≤ a^2) (he : a^2 = Real.log (1/p.k)) :
    (1-4*tau a)*M p (4*a) ≤ M p (step a)/C (p.k^2) 1 := by
  have hk := p.Kpos
  have hz := tax ha ha2
  rw [Wide.scale p.hk he] at hz
  obtain ⟨ht,h1,_⟩ := tau_info ha ha2
  have hc : 0 < C (p.k^2) 1 := by linarith [fee_one hk (by norm_num : (0:ℝ)<1)]
  have hle : (1-4*tau a)*C (p.k^2) 1 ≤ fraction a ^ 3 :=
    (mul_le_mul_of_nonneg_left (fee_le _ hk.le) (by linarith : 0 ≤ 1-4*tau a)).trans
      (loss_budget ht.le h1 hk.le hz)
  rw [le_div_iff₀ hc,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hle (M_pos p (by positivity)).le).trans (shrink p ha ha2)

theorem lower_given_packing (ha : 0 < a) (ha2 : 16 ≤ a^2)
    (he : a^2 = Real.log (1/p.k)) (hp : Packing p (step a) (step a^2/4)) :
    1-4*tau a ≤ p.optimum/(p.k^2*M p (4*a)) := by
  have hk := p.Kpos
  obtain ⟨T,had,ho,_⟩ := Trace.pair_exists p
  have hd := (interval ha ha2).2.2.1
  have hg : 0 < step a := by linarith
  have hs := tail_gt ha ha2
  rw [Wide.scale p.hk he] at hs
  have hx := finite_comparison had ho (show (0:ℝ)<1 by norm_num)
    (show 2*1 < step a by linarith)
    (show 0 < (step a)^2/2 by positivity) (by linarith)
    (show (0:ℝ)<1 by norm_num)
    (show step a^2/4 = min (step a^2/2/2) (step a^2/4) by
      rw [show step a^2/2/2 = step a^2/4 by ring,min_self]) hp
  have hu := hx.1
  rw [cost_as_cap p hg] at hu
  have hB : 0 ≤ B p T := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  rw [← div_div,le_div_iff₀ (M_pos p (by positivity))]
  exact (compare_lower ha ha2 he).trans ((le_add_of_nonneg_right
    (div_nonneg hB (by positivity : 0 ≤ 2*p.k^2))).trans hu)

theorem eq_4_2_given_packing (p : Parameters) (hD : 16 ≤ Real.log (1/p.k))
    (hp : ∀ d : ℝ, 2 < d → Packing p d (d^2/4)) :
    let D := Real.log (1/p.k)
    let r := p.optimum/(p.k^2*M p (4*√D))
    1-4*(Real.log D/D) ≤ r ∧ r ≤ 1+2*(Real.log D/D) := by
  intro D r
  have hd : 0 < D := by unfold D;linarith
  have he : (√D)^2 = Real.log (1/p.k) := Real.sq_sqrt hd.le
  have hh : 16 ≤ (√D)^2 := he.symm ▸ hD
  have h := lower_given_packing (Real.sqrt_pos.mpr hd) hh he
    (hp _ (interval (Real.sqrt_pos.mpr hd) hh).2.2.1)
  rw [show tau (√D) = Real.log D/D by unfold tau;rw [Real.sq_sqrt hd.le]] at h
  exact ⟨h,(eq_4_2_upper p hD).1⟩
end Wits.Gaussian.V13.Fin

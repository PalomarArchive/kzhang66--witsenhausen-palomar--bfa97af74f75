/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13PackSupport
public import Wits.V13PackSharp

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin.Pack
open Parameters Wide TableBound Transfer
set_option maxHeartbeats 1600000
set_option maxRecDepth 3900
variable {p : Parameters} {w x y a b d c u v t s k r h z : ℝ} {f g : ℝ → ℝ} {P : Set ℝ}

variable {T : ℝ → ℝ}

theorem identity (ht : Admissible p.source T (p.fit T)) (d : ℝ) :
    Integrable (fun x => excess p T d x (T x)) p.source ∧
    (∫ x, excess p T d x (T x) ∂p.source) + (∫ x, charge p T d x ∂p.source) +
      C (p.k^2) 1 * B p T / (2*p.k^2) = C (p.k^2) 1 * p.cost T (p.fit T)/p.k^2 := by
  have hh : Integrable (fun x => R (p.fit T) (T x)) p.source := ht.est.integral_prod_left
  have hi := hh.div_const (2*p.k^2)
  have hu : Integrable (fun x => C (p.k^2) 1*((x-T x)^2+R (p.fit T) (T x)/(2*p.k^2)))
      p.source := by
    simp_rw [sub_sq_comm _ (T _)]
    exact (ht.effort.add hi).const_mul _
  have hv : Integrable (charge p T d) p.source := cap_int _ (by positivity)
  refine ⟨hu.sub hv,?_⟩
  unfold excess
  rw [integral_sub hu hv,sub_add_cancel,integral_const_mul,bills ht]
  simp_rw [sub_sq_comm _ (T _)]
  rw [integral_add ht.effort hi,integral_div]
  unfold B
  have := p.hk
  field_simp
  ring

theorem nonnegative (ha : 0 < a) (ha2 : 16 ≤ a^2) (he : a^2 = Real.log (1/p.k))
    (ht : Admissible p.source T (p.fit T)) :
    0 ≤ (∫ x, excess p T (sep a) x (T x) ∂p.source) ∧ 0 ≤ B p T /p.k^2 ∧
    M p (sep a) ≤ ∫ x, charge p T (sep a) x ∂p.source := by
  refine ⟨integral_nonneg_of_ae ?_,div_nonneg
    (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _) p.Kpos.le,?_⟩
  · filter_upwards [ae_of_ae_map ht.sig.aemeasurable (support_full (p.source.map T))] with x hx
    exact H_nonneg ha ha2 he ht x hx
  have hd : 0 < sep a := by linarith [(choices ha ha2).2.2.1]
  rw [← cost_as_cap p hd]
  exact packing p hd (by positivity) _ (fun _ hv _ hu hne =>
    (reps_apart (criteria ha ha2 he ht) hv hu hne).le)
end Wits.Gaussian.V13.Fin.Pack

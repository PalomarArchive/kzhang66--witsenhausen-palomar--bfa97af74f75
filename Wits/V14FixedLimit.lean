/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14Drational
public import Wits.V14SharpConditional
public import Wits.V13InsideBound

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search V13.Design V13.Design.Mesh
open V13.Inverse V13.Refit V13.Knots V11
variable {p : Parameters} {T S V H : ℝ → ℝ} {K I : Set ℝ}
variable {a b t w ε δ α x z q r l c d : ℝ} {C : Finset ℝ}
variable {U Hs : ℕ → ℝ → ℝ} {D : ℕ → Finset ℝ} {F : ℝ → ℝ}
variable {M : ℕ → ℕ} {m n : ℕ}
open scoped Classical

theorem signal_size (ht : T ∈ p.canonical) :
    Real.sqrt (∫ x, T x^2 ∂p.source) ≤ 2*p.σ := by
  have he := p.signal_norm ht.1 (ht.2.1.le.trans
    ((cost_lower p.Kpos p.zero_policy.1).trans_eq p.zero_policy.2))
  rw [integral_map ht.1.sig.aemeasurable (by fun_prop : Measurable (fun y : ℝ => y^2)).aestronglyMeasurable] at he
  exact he

theorem fixed_limit (ht : T ∈ p.canonical) (hv : V ∈ p.canonical)
    (ha : ∀ n, Signal p (U n))
    (he : Tendsto (fun n => p.cost (U n) (p.fit T)) atTop (𝓝 p.optimum))
    (hu : ∀ᵐ x ∂p.source, Tendsto (fun n => U n x) atTop (𝓝 (V x))) : V = T := by
  have h := V13.Tail.self_best ht
  have hi (n : ℕ) := (gap_int h (ha n)).1
  have hp (n : ℕ) (x : ℝ) : 0 ≤ rowGap p T T (U n) x := sub_nonneg.mpr (h.opt x _)
  have hl : Tendsto (fun n => ∫ x, rowGap p T T (U n) x ∂p.source) atTop (𝓝 0) := by
    simp_rw [← gap_identity h (ha _),ht.2.1]
    simpa using he.sub_const p.optimum
  obtain ⟨k,hk,hz⟩ := loss_subseq hi hp hl
  refine canonical_ae hv ht (ae_unique p.Kpos p.source ?_ h.opt)
  filter_upwards [hu,hz] with x hx hz'
  have hc : Continuous (fun y => V13.Knots.bill p T x y - V13.Knots.bill p T x (T x)) := by
    have hc' := h.smooth
    unfold V13.Knots.bill row
    fun_prop
  have heq : V13.Knots.bill p T x (V x) - V13.Knots.bill p T x (T x) = 0 :=
    tendsto_nhds_unique ((hc.tendsto _).comp (hx.comp hk.tendsto_atTop)) hz'
  exact fun y => (sub_eq_zero.mp heq).le.trans (h.opt x y)

end Wits.Gaussian.V14

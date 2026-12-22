/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpNeighborhood
public import Wits.SharpSmall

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

theorem compact_locate (ht : T ∈ p.canonical) {δ η R m : ℝ} (hd : 0 < δ) (he : 0 < η)
    (hc : ∀ c : jumps T, |c.1| ≤ R → c ∈ C) (i : Bool) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x u, |x| ≤ R → |u| ≤ m → |T x| ≤ m →
      u ∈ closure (range T) → locate p T i C δ η t (x,u,T x) := by
  let A := Icc (-m) m ∩ closure (range T)
  have ha : IsCompact A := isCompact_Icc.inter_right isClosed_closure
  have hh : IsCompact (Icc (-R) R ×ˢ (A ×ˢ A)) := isCompact_Icc.prod (ha.prod ha)
  have h0 : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ Icc (-R) R ×ˢ (A ×ˢ A), locate p T i C δ η t y := by
    apply hh.eventually_forall_of_forall_eventually
    rintro ⟨x,u,v⟩ ⟨hx,⟨_,hu⟩,⟨_,hv⟩⟩
    have h : locate p T i C δ η 0 (x,u,v) := located ht hd he
      (fun c h => hc c (by rw [← h];exact abs_le.mpr hx)) hu hv
    exact (locate_near (C := C) (δ := δ) (η := η) (i := i) ht).mem_nhds
      (show (0,(x,u,v)) ∈ _ from h)
  filter_upwards [h0.filter_mono nhdsWithin_le_nhds] with t hb
  intro x u hx hu hv ha'
  exact hb (x,u,T x) ⟨abs_le.mp hx,⟨abs_le.mp hu,ha'⟩,
    ⟨abs_le.mp hv,subset_closure (mem_range_self _)⟩⟩

theorem cross_hat (ht : T ∈ p.canonical) {η t : ℝ} (ht0 : 0 < t)
    (hu : u ∈ closure (range T)) (hc : c ∈ C) (ho : opposite c u (T x))
    (hl : valQ p T i (x,u,T x) < topQ p T i c η)
    (hr : fallQ p c η < dens p x*(2*p.k^2*width c)) :
    dens p x*(t*dist2 i (p.fit T) u (T x)-toll p T x u) ≤ hats p T i C η t x := by
  have hh : fallQ p c η*|x-c.1| ≤ dens p x*toll p T x u := by
    apply le_trans (mul_le_mul_of_nonneg_right hr.le (abs_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cross_penalty ht hu ho) (gaussianPDFReal_nonneg ..)
  have he : triangle (t*topQ p T i c η) (fallQ p c η) c.1 x ≤ hats p T i C η t x :=
    Finset.single_le_sum (f := fun d => triangle (t*topQ p T i d η) (fallQ p d η) d.1 x)
      (fun _ _ => le_max_left _ _) hc
  dsimp only [valQ] at hl
  exact le_trans (by linarith only [hh,mul_le_mul_of_nonneg_left hl.le ht0.le])
    ((le_max_right _ _).trans he)

end Wits.Gaussian.Sharp

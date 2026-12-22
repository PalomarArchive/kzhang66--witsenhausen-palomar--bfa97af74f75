/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpNear

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 190000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}
open Central
variable {i : Bool} {c : jumps T} {C : Finset (jumps T)} {r e b : ℝ}

theorem locate_aux {δ : ℝ} {A : ℝ → ℝ → ℝ} {D : ℝ → ℝ} {B : Trip → ℝ}
    {l m W : jumps T → ℝ} (ha : Continuous (fun x : ℝ × ℝ => A x.1 x.2))
    (hd : Continuous D) (hb : Continuous B) :
    IsOpen {y : ℝ × Trip | A y.2.1 y.2.2.2 ≠ 0 ∨ |y.2.2.1-y.2.2.2| < δ ∨
    y.1*B y.2 < A y.2.1 y.2.2.1 ∨ ∃ c ∈ C, opposite c y.2.2.1 y.2.2.2 ∧
    B y.2 < l c ∧ m c < D y.2.1*W c} := by
  have hu :=
    ha.comp (show Continuous (fun z : ℝ × Trip => (z.2.1,z.2.2.1)) from by fun_prop)
  have hv :=
    ha.comp (show Continuous (fun z : ℝ × Trip => (z.2.1,z.2.2.2)) from by fun_prop)
  have hv' := hb.comp (show Continuous (fun z : ℝ × Trip => z.2) from continuous_snd)
  have h1 : Continuous (fun z : ℝ × Trip => z.2.2.1) := continuous_snd.snd.fst
  have h2 : Continuous (fun z : ℝ × Trip => z.2.2.2) := continuous_snd.snd.snd
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  change ∀ᶠ y in 𝓝 z, A y.2.1 y.2.2.2 ≠ 0 ∨ |y.2.2.1-y.2.2.2| < δ ∨
    y.1*B y.2 < A y.2.1 y.2.2.1 ∨ ∃ c ∈ C, opposite c y.2.2.1 y.2.2.2 ∧
    B y.2 < l c ∧ m c < D y.2.1*W c

  rcases hz with h|h|h|⟨c,hc,ho,h3,h4⟩
  · exact ((hv.tendsto z).eventually_ne h).mono fun _ e => .inl e
  · exact (((h1.sub h2).abs.tendsto z).eventually_lt_const h).mono fun _ e => .inr (.inl e)
  · exact (((continuous_fst.mul hv').tendsto z).eventually_lt (hu.tendsto z) h).mono
      fun _ e => .inr (.inr (.inl e))
  have ho' : ∀ᶠ y in 𝓝 z, opposite c y.2.2.1 y.2.2.2 := by
    rcases ho with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact (((h1.tendsto z).eventually_const_lt hl).and
        ((h2.tendsto z).eventually_lt_const hr)).mono fun _ e => .inl e
    exact (((h1.tendsto z).eventually_lt_const hl).and
      ((h2.tendsto z).eventually_const_lt hr)).mono fun _ e => .inr e
  have hm : Continuous (fun y : ℝ × Trip => D y.2.1*W c) :=
    (hd.comp continuous_snd.fst).mul continuous_const
  filter_upwards [ho',(hv'.tendsto z).eventually_lt_const h3,
    (hm.tendsto z).eventually_const_lt h4] with y hh h5 h6
  exact .inr (.inr (.inr ⟨c,hc,hh,h5,h6⟩))

theorem locate_near (ht : T ∈ p.canonical) {δ η : ℝ} :
    IsOpen {z : ℝ × Trip | locate p T i C δ η z.1 z.2} := by
  have hd : Continuous (dens p) := by unfold dens gaussianPDFReal;fun_prop
  exact locate_aux (C := C) (δ := δ) (A := charge p T) (B := valQ p T i)
    (l := fun c => topQ p T i c η) (m := fun c => fallQ p c η)
    (W := fun c => 2*p.k^2*width c) (charge_cont ht) hd (valQ_cont ht i)

end Wits.Gaussian.Sharp

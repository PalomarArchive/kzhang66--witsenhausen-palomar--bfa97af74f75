/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideSeparate
public import Wits.BoxActual

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 180000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}

structure Test (F : ℝ × ℝ → ℝ) (B : ℝ) : Prop where
  cont : Continuous F
  bound : 0 ≤ B
  nn : ∀ q, 0 ≤ F q
  le : ∀ q, F q ≤ B
  off : ∀ q : ℝ × ℝ, 2 < |q.2| → F q = 0

def cube : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
def slide (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) (u : ℝ × ℝ) :=
  bell (p.2.1+p.1*u.1)*F (p.2.1+p.1*u.1,p.2.2+p.1*u.2)
def peak (F : ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :=
  sSup (slide F (t,q) '' cube)
theorem cube_compact : IsCompact cube := isCompact_Icc.prod isCompact_Icc
theorem cube_nonempty : cube.Nonempty := ⟨(0,0),⟨by norm_num [mem_Icc],by norm_num [mem_Icc]⟩⟩

theorem slide_cont (hf : Test F B) : Continuous (Function.uncurry (slide F)) := by
  have := hf.cont
  have hc : Continuous bell := by unfold bell gaussianPDFReal;fun_prop
  unfold Function.uncurry slide
  fun_prop

theorem peak_cont (hf : Test F B) :
    Continuous (Function.uncurry (peak F)) :=
  by unfold Function.uncurry peak;exact cube_compact.continuous_sSup (f := slide F) (slide_cont hf)

theorem peak_max (hf : Test F B) (t : ℝ) (q : ℝ × ℝ) :
    ∃ u ∈ cube, peak F t q = slide F (t,q) u ∧ ∀ v ∈ cube, slide F (t,q) v ≤ slide F (t,q) u :=
  cube_compact.exists_sSup_image_eq_and_ge cube_nonempty
    (show Continuous (slide F (t,q)) by
      have := hf.cont
      have hc : Continuous bell := by unfold bell gaussianPDFReal;fun_prop
      unfold slide
      fun_prop).continuousOn

theorem peak_zero (hf : Test F B) (q : ℝ × ℝ) : peak F 0 q = bell q.1*F q := by
  obtain ⟨u,_,he,_⟩ := peak_max hf 0 q
  simp [he,slide]
theorem peak_ge (hf : Test F B) (ht : 0 < t) (hx : |x-q.1| ≤ t) (hy : |y-q.2| ≤ t) :
    bell x*F (x,y) ≤ peak F t q := by
  obtain ⟨u,_,he,hm⟩ := peak_max hf t q
  rw [he]
  have h (d : ℝ) (hd : |d| ≤ t) : d/t ∈ Icc (-1:ℝ) 1 := by
    rw [mem_Icc,← abs_le,abs_div,abs_of_pos ht,div_le_iff₀ ht,one_mul]
    exact hd
  apply le_trans _ (hm ((x-q.1)/t,(y-q.2)/t) ⟨h _ hx,h _ hy⟩)
  simp only [slide,mul_div_cancel₀ _ ht.ne',add_sub_cancel]
  ring_nf
  exact le_rfl
end Wits.Gaussian.Wide


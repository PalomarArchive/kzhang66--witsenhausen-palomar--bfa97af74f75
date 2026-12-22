/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13AlgoMajor

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Wits.Gaussian.V13.Knots.Algo
open Parameters Search V11 Central Refit Stage Sharp
open Oracle
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {a : Plant} {ε : ℚ} {p : Parameters} {C D : Finset ℚ} {n q m : ℕ} {τ b K : ℝ} {plan : p.Plan}

def totalBound (a : Plant) (d : Formula) :=
  plus (plus (prod (lit (majorX a d)) (prod a.s a.s)) (lit 32)) (lit (major0 a d))

theorem bound_integrable (a : Plant) (p : Parameters) (d : Formula) :
    Integrable (fun t : ℝ × ℝ => boundPair a d t.1 t.2) (p.source.prod noise) ∧
    (∫ t : ℝ × ℝ, boundPair a d t.1 t.2 ∂p.source.prod noise) =
      (majorX a d:ℝ)*p.σ^2+32+major0 a d := by
  have hx : Integrable (fun w : ℝ × ℝ => w.1^2) (p.source.prod noise) := by
    have hv : Integrable (fun x : ℝ => x^2) ((p.source.prod noise).map Prod.fst) := by
      simpa using p.source_moment.1
    exact hv.comp_measurable measurable_fst
  have hz : Integrable (fun w : ℝ × ℝ => w.2^2) (p.source.prod noise) := by
    have hv : Integrable (fun z : ℝ => z^2) ((p.source.prod noise).map Prod.snd) := by
      simpa [noise] using unit_second.1
    exact hv.comp_measurable measurable_snd
  have hi := hx.const_mul (majorX a d:ℝ)
  have hj := hz.const_mul 32
  have hh : (∫ z : ℝ, z^2 ∂noise) = 1 := by simpa only [sq_abs] using Quad.abs_moments.2.1
  refine ⟨(hi.add hj).add (integrable_const _),?_⟩
  have hc : Integrable (fun t : ℝ × ℝ => (majorX a d:ℝ)*t.1^2 + 32*t.2^2) (p.source.prod noise) := hi.add hj
  unfold boundPair
  rw [integral_add hc (integrable_const _),integral_add hi hj,
    integral_const_mul,integral_const_mul,integral_fun_fst (fun x : ℝ => x^2),
    integral_fun_snd (fun z : ℝ => z^2),integral_const,p.source_moment.2,hh]
  simp

theorem totalBound_valid (h : Matches a p) (d : Formula) :
    Valid (totalBound a d) (∫ t : ℝ × ℝ, boundPair a d t.1 t.2 ∂p.source.prod noise) := by
  rw [(bound_integrable a p d).2]
  have hc : Valid (lit 32) 32 := by simpa using Oracle.const_ok 32
  exact (((Oracle.const_ok _).mul h.s.square).add hc).add (Oracle.const_ok _)

end Wits.Gaussian.V13.Knots.Algo

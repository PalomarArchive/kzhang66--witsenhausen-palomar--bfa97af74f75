/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OracleProgram
public import Wits.CoverProgram

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.Oracle
open Parameters Search Grid Cutoff Quad
set_option maxHeartbeats 2100000

variable {p : Parameters} {a : Plant}

def costCap (a : Plant) (m : ℕ) :=
  (1+2*((m:ℚ)+2*size a.s)^4)*m*((base a.s a.hs)⁻¹*(2*m)+1/(2*(base a.k a.hk)^2))+
    8+2*outsideQ (base a.k a.hk) (size a.s)

theorem outside (h : Matches a p) : p.tailFactor ≤ (outsideQ (base a.k a.hk) (size a.s):ℝ) := by
  have hl := h.k.floor a.hk
  have hh := hs h
  have hk := p.hk
  have hp := p.hs
  have hv := hp.trans_le hh
  have hm : (0:ℝ) < base a.k a.hk := by exact_mod_cast base_pos _ _
  have hu : p.growthCap ≤ (growthQ (base a.k a.hk) (size a.s):ℝ) := by
    unfold growthCap D growthQ
    push_cast
    gcongr
  have h1 := p.cap_nn
  have h2 := h1.trans hu
  unfold outsideQ majorQ tailFactor outsideFactor envelope major
  push_cast
  gcongr

theorem cost_cap (h : Matches a p) (m : ℕ) : p.coverCoeff m ≤ (costCap a m:ℝ) := by
  have hl := h.k.floor a.hk
  have hh := hs h
  have hk := p.hk
  have hp := p.hs
  have hv := hp.trans_le hh
  have hm : (0:ℝ) < base a.k a.hk := by exact_mod_cast base_pos _ _
  have hx : (0:ℝ) < base a.s a.hs := by exact_mod_cast base_pos _ _
  have hd : p.maxDensity ≤ (base a.s a.hs:ℝ)⁻¹ :=
    (density_coarse p).trans ((inv_le_inv₀ hp hx).mpr (h.s.floor a.hs))
  unfold costCap coverCoeff multiplier
  push_cast
  have ho := outside h
  have hh0 : 0 ≤ p.maxDensity := by unfold maxDensity;positivity
  gcongr

theorem cost_slow (a : Plant) : Slow (fun m : ℕ => (costCap a m:ℝ)) := by
  have h : Slow (fun n : ℕ => ((n:ℝ)+2*size a.s)^4) := by
    simpa only [← pow_mul] using (Slow.linear.add (Slow.constant (2*(size a.s:ℝ)))).sq.sq
  have h1 := ((Slow.constant 1).add ((Slow.constant 2).mul h)).mul Slow.linear
  have h2 := ((Slow.constant (base a.s a.hs:ℝ)⁻¹).mul ((Slow.constant 2).mul Slow.linear)).add
    (Slow.constant (1/(2*(base a.k a.hk:ℝ)^2)))
  unfold costCap
  push_cast
  exact ((h1.mul h2).add (Slow.constant 8)).add (Slow.constant _)

theorem has_model (a : Plant) : ∃ p, Matches a p := by
  obtain ⟨k,hk,hk'⟩ := a.hk
  obtain ⟨s,hs,hs'⟩ := a.hs
  exact ⟨{k:=k,σ:=s,hk:=hk',hs:=hs',x:=RationalOrder.states},hk,hs⟩

theorem small_budget (a : Plant) :
    ∃ B : ℕ, ∀ n ≥ B, costCap a (rad a (6*n)) < (2:ℚ)^n := by
  obtain ⟨p,h⟩ := has_model a
  let w := plan h
  have ha := w.pos
  have hc : 0 < Real.log 2 / (7*w.A) := by positivity
  have hn : Tendsto (fun n : ℕ => 6*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 6*n;omega) tendsto_id
  have hl := ((cost_slow a _ hc).comp (w.large_m.comp hn)).eventually (gt_mem_nhds zero_lt_one)
  apply eventually_atTop.mp
  filter_upwards [hl,eventually_ge_atTop 1] with n h1 h2
  simp only [Function.comp_apply,neg_mul,Real.exp_neg,← div_eq_mul_inv] at h1
  rw [div_lt_iff₀ (Real.exp_pos _),one_mul] at h1
  rw [← Rat.cast_lt (K := ℝ),Rat.cast_pow,Rat.cast_ofNat]
  apply h1.trans_le
  rw [← Real.exp_log (show (0:ℝ)<2^n by positivity),Real.log_pow]
  exact Real.exp_le_exp.mpr (w.stage_exponent h2)

end Wits.Gaussian.Oracle

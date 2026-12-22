/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PenaltyTail
public import Wits.GridStages

@[expose] public section
/- Appendix C. A finite grid stage from the five explicit cutoff tests.
   Downward rounding here is applied to exact real integrals. This proves
   the analytic error budget, independent of an arithmetic implementation. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Grid Cutoff
set_option maxHeartbeats 1400000
variable (p : Parameters)
def gridN (m : ℕ) := 100*m^2

structure Checks (q m : ℕ) : Prop where
  large : 8*(1+(p.σ+1)+p.D) < (m:ℝ)
  late : q+1 ≤ m^2
  obs : radius p.σ m (gridN m) ≤ precision m (p.σ+1) (tau q)
  rounding : p.modulus m * m * (1/2:ℝ)^(gridN m) ≤ tau q
  omitted : (1/2:ℝ)^(gridN m)+(2:ℝ)^(-(m:ℝ)^2/64) ≤ tau q
  source : (∫ x, p.srcTail m x ∂p.source) ≤ tau q
  noiseTail : (∫ z, tail m (p.σ+1) z ∂noise) ≤ tau q

def cellScore (m N n : ℕ) (s : Bits) (d A : ℝ → ℝ) :=
  down n ((∫ x, A x ∂p.source)+p.subtotal m N n s d A)

theorem tau_bound (q : ℕ) : 9*tau q ≤ 1 := by
  have h := pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (n := q+4)
  unfold tau η
  linarith

theorem mesh_control {m n : ℕ} {τ : ℝ} (hn : p.modulus m * mesh n ≤ τ) :
    mesh n ≤ τ := (le_mul_of_one_le_left (by unfold mesh;positivity) (p.modulus_one m)).trans hn

theorem from_checks {m q : ℕ} (h : p.Checks q m) :
    0 < m ∧ p.D+1 ≤ (m:ℝ)/8 ∧ p.D ≤ (m:ℝ)/8 ∧
    (1/2:ℝ)^(gridN m)+remote m ≤ tau q := by
  have hd : 0 < p.D := p.family.hd
  refine ⟨Nat.cast_pos (α := ℝ) |>.mp ?_,?_,?_,
    (add_le_add le_rfl (remote_le m)).trans h.omitted⟩ <;> linarith [h.large,p.hs]

theorem grid_score_bounds {m q n : ℕ} (h : p.Checks q m)
    (hn : p.modulus m * mesh n ≤ tau q) {r s : Bits}
    (hrs : rank r (2*(gridN m)^2) = rank s (2*(gridN m)^2))
    {S d A : ℝ → ℝ} (hd : Observation p.σ m (gridN m) (tau q) r d)
    (ha : p.StateData m (tau q) r d A S) :
    let f := p.cellScore m (gridN m) n s d A
    |(f:ℝ)-p.F r| ≤ 18*tau q ∧ p.cost S d ≤ (f:ℝ)+4*tau q := by
  intro f
  obtain ⟨_,hl,_,hw⟩ := p.from_checks h
  have hp := penalty_error p.family.tests r m (gridN m) (tau_pos q) hw
    (a := p.estimated m (gridN m) n s d A)
    (fun j hj hx => p.price_at hl hn h.rounding ⟨hj,hx⟩ hrs hd ha) (by
      intro j _ hx
      have hs : (m:ℝ)/8 < |p.x j| := hx
      exact if_neg (fun h' : p.includedAt m (gridN m) j => not_le_of_gt hs h'.2))
  change |p.subtotal m (gridN m) n s d A - ∑' j, p.family.tests.charge r j| ≤ 11*tau q at hp
  obtain ⟨ha',hc⟩ := p.state_average (tau_pos q) hd ha h.source
  have hf : |(f:ℝ)-((∫ x, A x ∂p.source)+p.subtotal m (gridN m) n s d A)| ≤ tau q :=
    (down_error _ _).trans (p.mesh_control hn)
  rw [abs_le] at hp ha' hf
  unfold F Tests.total
  constructor
  · apply abs_le.mpr
    constructor <;> linarith only [hp.1,hp.2,ha'.1,ha'.2,hf.1,hf.2]
  linarith only [hc,hf.1,p.subtotal_nn m (gridN m) n s d A]

structure Evaluation (q m : ℕ) (r : Bits) (f : ℚ) (U d : ℝ → ℝ) : Prop where
  finite : RationalStep U ∧ RationalStep d
  adm : Admissible p.source U d
  score : |(f:ℝ)-p.F r| ≤ 18*tau q
  cost : p.cost U d ≤ (f:ℝ)+4*tau q
  sig : ∀ x, |U x| ≤ 2*|x|+(p.D+1/p.k+1)
  receiver : Observation p.σ m (gridN m) (tau q) r d
  gap : ∀ x : ℝ, |x| ≤ (m:ℝ)/8 → p.missed (gridN m) x → p.gap r x (U x) ≤ 9*tau q
  prescribed : ∀ j, p.includedAt m (gridN m) j → |U (p.x j)-p.family.tests.V r j| ≤ 2*tau q

theorem uniform_grid_stage (hp : p.rationalStates) (hi : Function.Injective p.x)
    {m q : ℕ} (h : p.Checks q m) (s : Bits) :
    ∃ (f : ℚ) (U d : ℝ → ℝ), ∀ r, rank r (2*(gridN m)^2) = rank s (2*(gridN m)^2) →
      p.Evaluation q m r f U d := by
  obtain ⟨hm,hl,hl',_⟩ := p.from_checks h
  have ht := tau_pos q
  have ht' := tau_bound q
  obtain ⟨l,b,_,_,_,hd⟩ := observation_table hm (show 100*m^2 ≤ gridN m from le_rfl)
    p.hs ht (by linarith) h.obs h.noiseTail
  let d := receiver p.σ (gridN m) m l b s
  have hh := mesh_zero.const_mul (p.modulus m)
  rw [mul_zero] at hh
  obtain ⟨n,hn',hn⟩ := ((eventually_ge_atTop m).and (hh.eventually (ge_mem_nhds ht))).exists
  obtain ⟨a,v,ha⟩ := p.state_table (N := gridN m) hl' hm ht ht' hn hn' d
  let A := stateRead m n a
  let S := stateRead m n v
  refine ⟨p.cellScore m (gridN m) n s d A,p.edited m (gridN m) n s S,d,?_⟩
  intro r hrs
  have hobs : Observation p.σ m (gridN m) (tau q) r d := hd r s hrs
  have hstate := ha r hobs
  obtain ⟨hf,had,he,hg,hr⟩ := p.edited_table (n := n) (s := s) hp hstate hobs
  obtain ⟨h1,h2⟩ := p.grid_score_bounds h hn hrs hobs hstate
  refine ⟨⟨hf,hobs.rational⟩,had,h1,he.le.trans h2,hg,hobs,hr,?_⟩
  intro j hj
  rw [edited,write_eq hi _ _ hj.1]
  exact (le_mul_of_one_le_left (abs_nonneg _) (p.modulus_one m)).trans
    (p.labels_estimate hl hn h.rounding hj hrs).2.2

theorem eq_4_6 (hp : p.rationalStates) (hi : Function.Injective p.x)
    {m q : ℕ} (h : p.Checks q m) (s : Bits) :
    ∃ (f : ℚ) (U d : ℝ → ℝ), RationalStep U ∧ RationalStep d ∧
      ∀ r, rank r (2*(gridN m)^2) = rank s (2*(gridN m)^2) →
        |(f:ℝ)-p.F r| ≤ η q/2 ∧ p.cost U d ≤ (f:ℝ)+η q/2 := by
  obtain ⟨f,U,d,hf⟩ := p.uniform_grid_stage hp hi h s
  refine ⟨f,U,d,(hf s rfl).finite.1,(hf s rfl).finite.2,?_⟩
  intro r hr
  have hs := (hf r hr).score
  have hc := (hf r hr).cost
  unfold tau at hs hc
  constructor <;> linarith [eta_pos q]
end Wits.Gaussian.Parameters

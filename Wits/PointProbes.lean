/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CanonicalPoints

@[expose] public section
/- Appendix C. Choose stages late enough for an outward dyadic margin.
   Probe points avoid all exceptional inputs of the table. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Grid
set_option maxHeartbeats 900000
variable (p : Parameters)

theorem rational_without (n : ℕ) (a b : ℝ) (h : a < b) :
    ∃ u : ℚ, a < (u:ℝ) ∧ (u:ℝ) < b ∧ p.missed n u := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨u,hu,hv⟩ := exists_rat_btwn h
    exact ⟨u,hu,hv,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    by_cases hx : a < p.x n
    · obtain ⟨u,hu,hv,hm⟩ := ih a (min b (p.x n)) (lt_min h hx)
      obtain ⟨h1,h2⟩ := lt_min_iff.mp hv
      refine ⟨u,hu,h1,?_⟩
      intro j hj
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hlt
      · exact h2.ne
      exact hm j hlt
    obtain ⟨u,hu,hv,hm⟩ := ih a b h
    refine ⟨u,hu,hv,?_⟩
    intro j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hlt
    · exact (lt_of_le_of_lt (not_lt.mp hx) hu).ne'
    exact hm j hlt

def pad (i : ℕ) : ℚ := (1/2:ℚ)^(i+1)
theorem pad_pos (i : ℕ) : 0 < (pad i:ℝ) := by unfold pad; positivity
theorem pad_small (i : ℕ) : (pad i:ℝ) ≤ 1 := by
  unfold pad
  push_cast
  exact pow_le_one₀ (by norm_num) (by norm_num)
theorem pad_zero : Tendsto (fun i => (pad i:ℝ)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  simpa [pad,pow_succ] using h.mul_const (1/2:ℝ)

structure ProbeData where
  e : Data
  S : Tables
  h : Tables
  N : ℕ → ℕ
  B : ℝ
  rad : ℕ → ℝ
  high : ∀ M : ℝ, ∀ᶠ q in atTop, M ≤ rad q
  obj : e.F = p.F
  finite : ∀ q r, RationalStep (S q r)
  rationalH : ∀ q r y, ∃ v : ℚ, h q r y = v
  signal : ∀ q r x, trunc (e.width q) r = r → |S q r x| ≤ 2*|x|+B
  row : ∀ q r x, |x| ≤ rad q → p.missed (N q) x → |p.gap r x (via e S q r x)| ≤ 9*tau q
  localH : ∀ q r y, |y| ≤ rad q → |via e h q r y - p.d r y| ≤ tau q

def StageTables.probeData {p : Parameters} (w : p.StageTables) : p.ProbeData :=
  ⟨w.e,w.S,w.h,w.N,p.tableBound,fun q => (q:ℝ)+1,high_stage,w.obj,
    fun q r => (w.finite q r).1,fun q r => (w.finite q r).2.rat,
    fun q r x _ => w.signal q r x,w.row,w.localH⟩

namespace ProbeData
variable {p} (w : p.ProbeData)

structure Probes (x y : ℝ) where
  q : ℕ → ℕ
  l : ℕ → ℚ
  u : ℕ → ℚ
  mono : StrictMono q
  late : ∀ i, 2*(i+1) ≤ q i
  left : ∀ i, x-2*pad i < (l i:ℝ) ∧ (l i:ℝ) < x-pad i ∧ p.missed (w.N (q i)) (l i)
  right : ∀ i, x+pad i < (u i:ℝ) ∧ (u i:ℝ) < x+2*pad i ∧ p.missed (w.N (q i)) (u i)
  X : ∀ i, |x|+2 ≤ w.rad (q i)
  Y : ∀ i, |y| ≤ w.rad (q i)
  small : ∀ i, tau (q i) ≤ pad i
  margin : ∀ i, 9*tau (q i) ≤ 2*p.k^2*(pad i:ℝ)*pad i

theorem probes (x y : ℝ) : Nonempty (w.Probes x y) := by
  have ht : Tendsto (fun q => 9*tau q) atTop (𝓝 0) := by simpa using tau_zero.const_mul 9
  have hh (i : ℕ) : ∀ᶠ q : ℕ in atTop, 2*(i+1) ≤ q ∧ |x|+2 ≤ w.rad q ∧
      |y| ≤ w.rad q ∧ tau q ≤ pad i ∧ 9*tau q ≤ 2*p.k^2*(pad i:ℝ)*pad i := by
    have h1 := pad_pos i
    have h2 := p.Kpos
    exact (eventually_ge_atTop _).and ((w.high _).and ((w.high _).and
      ((tau_zero.eventually (ge_mem_nhds h1)).and (ht.eventually (ge_mem_nhds (by positivity))))))
  choose k hk using fun i => eventually_atTop.1 (hh i)
  let q := growing k
  obtain ⟨hm,hu⟩ := growing_properties k
  have hq (i) := hk i (q i) (hu i).le
  choose l hl using fun i => p.rational_without (w.N (q i)) (x-2*pad i) (x-pad i)
    (by linarith [pad_pos i])
  choose u hu' using fun i => p.rational_without (w.N (q i)) (x+pad i) (x+2*pad i)
    (by linarith [pad_pos i])
  exact ⟨q,l,u,hm,fun i => (hq i).1,hl,hu',fun i => (hq i).2.1,fun i => (hq i).2.2.1,
    fun i => (hq i).2.2.2.1,fun i => (hq i).2.2.2.2⟩

theorem probe_bounds {x : ℝ} {z : ℕ → ℚ}
    (hz : ∀ i, x-2*pad i < (z i:ℝ) ∧ (z i:ℝ) < x+2*pad i) :
    (∀ i, |(z i:ℝ)| ≤ |x|+2) ∧ Tendsto (fun i => (z i:ℝ)) atTop (𝓝 x) := by
  constructor
  · intro i
    apply abs_le.mpr
    constructor <;> linarith [(hz i).1,(hz i).2,pad_small i,le_abs_self x,neg_le_abs x]
  have hl := tendsto_const_nhds (x := x) |>.sub (pad_zero.const_mul 2)
  have hu := (pad_zero.const_mul 2).const_add x
  rw [mul_zero,sub_zero] at hl
  rw [mul_zero,add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun i => (hz i).1.le) (fun i => (hz i).2.le)

theorem absorb {i q : ℕ} {a t : ℝ} (ht : (pad i:ℝ) ≤ t)
    (hm : 9*tau q ≤ 2*p.k^2*(pad i:ℝ)*pad i)
    (h : 2*p.k^2*t*a ≤ 9*tau q) : a ≤ pad i := by
  have hk := p.Kpos
  have hp := pad_pos i
  have tt := hp.trans_le ht
  apply le_of_mul_le_mul_left _ (show 0 < 2*p.k^2*t by positivity)
  exact h.trans (hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by positivity)) hp.le))
end ProbeData
end Wits.Gaussian.Parameters

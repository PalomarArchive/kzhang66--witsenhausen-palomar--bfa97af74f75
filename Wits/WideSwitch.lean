/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideLocal

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Wide
open Parameters TableBound Transfer
set_option maxHeartbeats 460000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}

theorem forced_cut (ht : T ∈ p.canonical) (hb : 0 < b)
    (hhi : T u+b ≤ T v)
    (hm : ∀ x ∈ Icc u v, T x-T u < b ∨ d < T x-T u) :
    ∃ r ∈ Ioc u v, d-b ≤ T r-leftSignal T r := by
  let r := Gain.cut T (T u+b)
  have h1 : u < r := lt_of_not_ge (fun h => not_le.mpr (lt_add_of_pos_right _ hb)
    ((cut_le ht _ _).mp h))
  have h2 : r ≤ v := (cut_le ht _ _).mpr hhi
  have hh : T u+b ≤ T r := (cut_le ht _ _).mp le_rfl
  have hl : leftSignal T r ≤ T u+b := (cut_range ht (T u+b)).1
  have he := (hm r ⟨h1.le,h2⟩).resolve_left (by linarith)
  exact ⟨r,⟨h1,h2⟩,by linarith⟩

def opening (ε : ℝ) := 4+3*ε
theorem two_ends (he : 0 < ε) (he' : ε ≤ 1) (hγ : γ < 4) :
    ∀ᶠ a : ℝ in atTop, ∀ p : Parameters, ∀ T ∈ p.canonical, K a = p.k^2 →
      ∀ x y, p.σ*y = p.σ*x+opening ε*a → excess p T a x < ε → excess p T a y < ε →
      ∃ r ∈ Ioc (p.σ*x) (p.σ*y), γ*a ≤ T r-leftSignal T r := by
  have hq := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).const_div_atTop 1
  have hh := spacing_limit.sub hq
  rw [sub_zero] at hh
  filter_upwards [separation,eventually_ge_atTop (10:ℝ), hq.eventually (gt_mem_nhds he),
    hh.eventually (lt_mem_nhds hγ)] with a hs ha hd hg
  intro p T ht hk x y hy hx hz
  have hp : 0 < a := by linarith
  have h1 := abs_le.mp (near_move hp he hx)
  have h2 := abs_le.mp (near_move hp he hz)
  have h0 : 1/a^2*a = 1/a := by field_simp
  have h3 : T (p.σ*x)+1/a ≤ T (p.σ*y) := by
    unfold opening at hy
    linarith only [h1.2,h2.1,hy,h0,mul_lt_mul_of_pos_right hd hp]
  have hm : ∀ z ∈ Icc (p.σ*x) (p.σ*y),
      T z-T (p.σ*x) < 1/a ∨ spacing a*a < T z-T (p.σ*x) := by
    intro z h
    have hu : p.σ*y ≤ p.σ*x+7*a := by unfold opening at hy; nlinarith
    have he' {z : ℝ} := near_segment (z := z) ht ha hk (hx.trans_le he')
    have hw := hs _ (finite ht.1).1 _ _
      (he' (z := z) ⟨h.1,h.2.trans hu⟩) (he' (z := p.σ*x) ⟨le_rfl,by linarith⟩)
    rwa [abs_of_nonneg (sub_nonneg.mpr ((Gain.target ht).inc.monotone h.1))] at hw
  obtain ⟨r,hr,hr'⟩ := forced_cut ht (by positivity : 0 < 1/a) h3 hm
  refine ⟨r,hr,le_trans ?_ hr'⟩
  exact (mul_le_mul_of_nonneg_right hg.le hp.le).trans_eq (by rw [sub_mul,h0])

end Wits.Gaussian.Wide

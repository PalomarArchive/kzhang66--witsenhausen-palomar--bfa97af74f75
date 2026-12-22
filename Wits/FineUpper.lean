/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineTail
public import Wits.GainSelection

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {C d f W e : ℝ} {I J : Set ℝ} {M : ℕ}

def scaled (p : Parameters) (N : ℕ) := (N:ℝ)^2*(p.JN N-p.optimum)
theorem JN_le (hs : Admissible p.source S h) (hl : levels N S) : p.JN N ≤ p.cost S h := by
  apply csInf_le
  · refine ⟨p.optimum,?_⟩
    rintro _ ⟨S',h',ha,_,rfl⟩
    exact cost_lower p.Kpos ha
  exact ⟨_,_,hs,hl,rfl⟩

theorem nearly (ht : T ∈ p.canonical) (hb : (∫ x, mass p T x) < B) :
    ∀ᶠ n : ℕ in atTop, ∃ U, Admissible p.source U (p.fit T) ∧ levels n U ∧
        (n:ℝ)^2*(p.cost U (p.fit T)-p.optimum) ≤ p.k^2/12*B^3 := by
  have h : 0 < B := (mass_positive ht).trans hb
  have hl : Tendsto (fun n : ℕ => B/(n:ℝ)) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos h (by positivity)
  filter_upwards [hl.eventually (global_supply ht B hb),eventually_gt_atTop 0] with n hc hn
  obtain ⟨m,hm,U,hu,hf,⟨A,hA,ha⟩,hc'⟩ := hc
  have hn' : 0 < (n:ℝ) := by positivity
  have hmn : (m:ℝ) ≤ n := by
    rw [← mul_div_assoc,div_le_iff₀ hn'] at hm
    exact le_of_mul_le_mul_right (by linarith only [hm] : (m:ℝ)*B ≤ n*B) h
  have ha' := admissible_range ht hu hf
  refine ⟨U,ha',⟨A,hA.trans (by exact_mod_cast hmn),fun x => ha x (mem_univ _)⟩,?_⟩
  rw [setIntegral_univ,Gain.charge_cost ht ha'] at hc'
  apply (mul_le_mul_of_nonneg_left hc' (sq_nonneg (n:ℝ))).trans
  exact le_of_eq (by field_simp)

theorem upper (ht : T ∈ p.canonical) (hb : A p T < B) :
    ∀ᶠ n in atTop, scaled p n < B := by
  let w := ∫ x, mass p T x
  have hc : Continuous (fun y : ℝ => p.k^2/12*y^3) := by fun_prop
  have h : ∀ᶠ y in 𝓝[>] w, p.k^2/12*y^3 < B :=
    hc.continuousWithinAt.eventually (gt_mem_nhds hb)
  have h' : ∀ᶠ y in 𝓝[>] w, w < y := self_mem_nhdsWithin
  obtain ⟨y,hy,hy'⟩ := (h.and h').exists
  filter_upwards [nearly ht hy'] with n hn
  obtain ⟨U,hu,hl,hc⟩ := hn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub (JN_le hu hl) le_rfl)
    (sq_nonneg _)) (hc.trans_lt hy)

theorem competitor (p : Parameters) (hl : 1 ≤ N) (n : ℕ) :
    ∃ S h, Admissible p.source S h ∧ levels N S ∧
      (N:ℝ)^2*(p.cost S h-p.optimum) < scaled p N + η n := by
  have hp : 0 < (N:ℝ)^2 := by have : 0 < N := hl;positivity
  have he : p.JN N < p.JN N+η n/(N:ℝ)^2 := lt_add_of_pos_right _ (div_pos (eta_pos n) hp)
  have hx : {c | ∃ S h, Admissible p.source S h ∧ levels N S ∧ p.cost S h = c}.Nonempty :=
    ⟨_,_,_,p.zero_policy.1,⟨{0},by simpa using hl,by simp⟩,rfl⟩
  obtain ⟨c,⟨S,h,ha,hg,hc⟩,hd⟩ := exists_lt_of_csInf_lt hx he
  refine ⟨S,h,ha,hg,?_⟩
  have hd' := (lt_div_iff₀ hp).mp (show c-p.JN N < η n/(N:ℝ)^2 by linarith)
  rw [hc,scaled]
  linarith

end Wits.Gaussian.Fine

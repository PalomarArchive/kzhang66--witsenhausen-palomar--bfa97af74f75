/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.JointCost
public import Wits.Global

@[expose] public section
/- Finite rational tests exist. Their mathematical characterization does
   not require complexity estimates. Width selection here is noncomputable.
   This module makes no assertion about the program in Appendix C. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Wits.Search
set_option maxHeartbeats 800000

theorem trunc_lim {r : ℕ → Bits} {s : Bits} {k : ℕ → ℕ}
    (hr : Tendsto r atTop (𝓝 s)) (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => trunc (k n) (r n)) atTop (𝓝 s) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply (tendsto_pi_nhds.mp hr i).congr'
  filter_upwards [hk.eventually (eventually_gt_atTop i)] with n hn
  simp only [trunc,if_pos hn]

theorem trunc_uniform {F : Bits → ℝ} (hc : Continuous F) {ε : ℝ} (h : 0 < ε) :
    ∃ k, ∀ n ≥ k, ∀ r, |F (trunc n r) - F r| < ε := by
  by_contra! hf
  choose k hk r hr using hf
  obtain ⟨s,_,φ,hφ,ht⟩ := isCompact_univ.tendsto_subseq (x := r) (fun _ => mem_univ _)
  have he : Tendsto (k ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hk tendsto_id).comp hφ.tendsto_atTop
  have hx := (((hc.tendsto s).comp (trunc_lim ht he)).sub ((hc.tendsto s).comp ht)).abs
  rw [sub_self,abs_zero] at hx
  obtain ⟨i,hi⟩ := (hx.eventually (gt_mem_nhds h)).exists
  exact (not_lt.mpr (hr (φ i))) hi

def growing (k : ℕ → ℕ) : ℕ → ℕ
| 0 => k 0 + 1
| q+1 => max (k (q+1)+1) (growing k q + 1)

theorem growing_properties (k : ℕ → ℕ) :
    StrictMono (growing k) ∧ ∀ q, k q < growing k q := by
  constructor
  · apply strictMono_nat_of_lt_succ
    intro n
    rw [growing]
    omega
  · intro n
    cases n <;> rw [growing] <;> omega

def rationalSquare (d : Data) : Prop :=
  (∃ N : ℕ → ℕ, StrictMono N ∧ (∀ q, 0 < N q) ∧ ∀ q, d.width q = 2*(N q)^2) ∧
  (∀ q s, ∃ a : ℚ, d.score q s = (a:ℝ))

theorem finite_rational_scores {F : Bits → ℝ} (hc : Continuous F) :
    ∃ d : Data, d.F = F ∧ rationalSquare d := by
  have he (q : ℕ) := trunc_uniform hc (show 0 < η q/4 by have := eta_pos q; positivity)
  choose k hk using he
  let N := growing k
  obtain ⟨hm,hu⟩ := growing_properties k
  have hw : StrictMono (fun q => 2*(N q)^2) := by
    intro a b h
    have hl : N a < N b := hm h
    dsimp
    nlinarith
  have hx (q : ℕ) (r : Bits) := exists_rat_btwn (show F r < F r+η q/4 by linarith [eta_pos q])
  choose A h1 h2 using hx
  have herr (q : ℕ) (s : Bits) : |(A q (trunc (2*(N q)^2) s):ℝ)-F s| ≤ η q/2 := by
    have hl : k q ≤ 2*(N q)^2 := by have hh : k q < N q := hu q; nlinarith
    have hh := abs_lt.mp (hk q _ hl s)
    have ha := h1 q (trunc (2*(N q)^2) s)
    have hb := h2 q (trunc (2*(N q)^2) s)
    exact abs_le.mpr (by constructor <;> linarith [eta_pos q])
  exact ⟨⟨_,hw,fun q s => A q s,F,herr⟩,rfl,
    ⟨N,hm,fun q => lt_of_le_of_lt (Nat.zero_le _) (hu q),fun _ => rfl⟩,
    fun q s => ⟨A q s,rfl⟩⟩

end Wits.Search

namespace Wits.Gaussian.Parameters
open Wits.Search
variable (p : Parameters)

theorem score_existence : ∃ d : Data, d.F = p.F ∧ rationalSquare d :=
  finite_rational_scores p.objective_cont

theorem finite_test_characterization :
    ∃ d : Data, d.F = p.F ∧ rationalSquare d ∧
      ∀ S h, Admissible p.source S h →
        (p.cost S h = p.optimum ↔
          ∃ r, same p.source S h (p.T r) (p.d r) ∧ ∀ q, d.pass q r) := by
  obtain ⟨d,he,hr⟩ := p.score_existence
  exact ⟨d,he,hr,fun _ _ ha => p.tests_iff d he ha⟩

theorem selected_minimizer :
    ∃ d : Data, d.F = p.F ∧ rationalSquare d ∧
      ∃ r, Tendsto d.seq atTop (𝓝 r) ∧ (∀ s, p.F s = p.optimum → Before r s) ∧
        p.F r = p.optimum ∧ Admissible p.source (p.T r) (p.d r) ∧
        p.cost (p.T r) (p.d r) = p.optimum ∧
        (∀ j, p.family.tests.V r j = p.T r (p.x j)) ∧
        (∀ x, Tendsto (p.T r) (𝓝[>] x) (𝓝 (p.T r x))) := by
  obtain ⟨d,he,hr⟩ := p.score_existence
  obtain ⟨r,ht,hl,hf,ha,hj,_,hv,hc⟩ := p.selected_solution d he
  exact ⟨d,he,hr,r,ht,hl,hf,ha,hj,hv,hc⟩

theorem rational_enclosures :
    ∃ d : Data, d.F = p.F ∧ rationalSquare d ∧
      ∀ q, ∃ L U : ℚ, (L:ℝ) = d.z q-η q/2 ∧ (U:ℝ) = d.z q+η q/2 ∧
       (L:ℝ) ≤ p.optimum ∧ p.optimum ≤ (U:ℝ) ∧ (U:ℝ)-(L:ℝ) = η q := by
  obtain ⟨d,he,hr⟩ := p.score_existence
  refine ⟨d,he,hr,fun q => ?_⟩
  obtain ⟨z,hz⟩ := hr.2 q (trunc (d.width q) (d.min_score q).choose)
  change d.z q = (z:ℝ) at hz
  have h := p.score_bounds d he q
  refine ⟨z-(1/2:ℚ)^(q+4)/2,z+(1/2:ℚ)^(q+4)/2,?_⟩
  rw [hz,η] at h ⊢
  push_cast
  exact ⟨rfl,rfl,h.1,h.2,by ring⟩
end Wits.Gaussian.Parameters

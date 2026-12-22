/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.JointTerms

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
namespace Family
open Branch
variable {ι : Type} [Fintype ι] [Nonempty ι] {p : Parameters} {T : ℝ → ℝ} (G : Family ι p T)

omit [Fintype ι] [Nonempty ι] in
theorem ratio (i : ι) :
    Tendsto (fun n : ℕ => (n:ℝ)/(G.L i n:ℝ)) atTop (𝓝 (G.s i)⁻¹) := by
  simpa only [inv_div] using (G.share i).inv₀ (G.pos i).ne'

theorem joint_rate {q : ℕ} (hr : ∀ i, G.rate q i) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, (∀ x ∈ G.region, |G.join n x| ≤ C) ∧ ∀ y,
      |numerator p.source G.region (G.join n) T (p.fit T) y| ≤ majorant C y/(n:ℝ)^q := by
  unfold rate at hr
  choose A ha h using hr
  let d := fun i => (G.s i)⁻¹ + 1
  let k := (Fintype.card ι:ℝ)
  have hk : 0 < k := by unfold k;exact_mod_cast Fintype.card_pos
  let c := fun i => max (A i) (k * d i ^ q * A i)
  let C := ∑ i, c i
  have hc (i) : 0 < c i := lt_max_of_lt_left (ha i)
  have hb (i) : c i ≤ C := Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_univ i)
  have hA (i) : A i ≤ C := (le_max_left _ _).trans (hb i)
  have hd : ∀ᶠ n : ℕ in atTop, ∀ i, (n:ℝ)/(G.L i n:ℝ) ≤ d i :=
    eventually_all.mpr fun i => (G.ratio i).eventually
      (ge_mem_nhds (lt_add_one _))
  refine ⟨C,Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty,?_⟩
  filter_upwards [eventually_all.mpr h, hd, eventually_gt_atTop (0:ℕ)] with n hn hen hn'
  constructor
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [G.inside i n hi]
    exact ((hn i).1 x hi).trans (hA i)
  intro y
  rw [G.joined_numerator]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hp (i) : |numerator p.source (G.D i) (G.U i n) T (p.fit T) y| ≤
      majorant C y/(n:ℝ)^q/k := by
    have hm : 0 ≤ majorant (A i) y := by have := ha i; unfold majorant;positivity
    apply ((hn i).2 y).trans
    rw [le_div_iff₀ hk,le_div_iff₀ (by positivity)]
    apply le_trans _ (enlarge (ha i).le (hA i) (show k*d i^q*A i ≤ C from
      (le_max_right _ _).trans (hb i)) y)
    rw [show majorant (A i) y/(G.L i n:ℝ)^q*k*(n:ℝ)^q =
        k*((n:ℝ)/(G.L i n:ℝ))^q*majorant (A i) y by rw [div_pow]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hen i) q) hk.le) hm
  apply (Finset.sum_le_sum fun i _ => hp i).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel₀ _ hk.ne'
end Family
end Wits.Gaussian.Spline

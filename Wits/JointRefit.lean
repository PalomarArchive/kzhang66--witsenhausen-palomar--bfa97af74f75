/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.JointBound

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

def benefit (n : ℕ) := p.cost (G.join n) (p.fit T) - reduced p (G.join n)
def leading (i : ι) := ∫ x in G.D i, (G.H i).coeff x
def total := ∑ i, G.leading i / G.s i ^ 4

theorem refit_order {q : ℕ} (hr : ∀ i, G.rate q i) :
    ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, 0 ≤ G.benefit n ∧ G.benefit n ≤ B/(n:ℝ)^(q*2) := by
  obtain ⟨C,hC,hc⟩ := G.joint_rate hr
  let B := ∫ y, budget (p.source.real G.region * unitFactor) C y
  refine ⟨|B|,abs_nonneg _,?_⟩
  filter_upwards [hc,eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hh := savingScale (K := p.k^2) (by positivity : 0 < (n:ℝ)^q) hC.le
    p.source_moment.1 (G.joined_adm n) G.original.1 G.region_meas G.region_mass
    (fun x hx => G.away n hx) hn.1 hn.2
  rw [← pow_mul] at hh
  exact ⟨hh.1,hh.2.trans (div_le_div_of_nonneg_right (le_abs_self B) (by positivity))⟩
theorem order6 :
    ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, 0 ≤ G.benefit n ∧ G.benefit n ≤ B/(n:ℝ)^6 :=
  G.refit_order G.pinned_rate
theorem order8 (he : ∀ i, G.E i = ∅) :
    ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, 0 ≤ G.benefit n ∧ G.benefit n ≤ B/(n:ℝ)^8 :=
  G.refit_order (G.free_rate he)

omit [Nonempty ι] [Fintype ι] in
theorem scaled (i : ι) : Tendsto (fun n : ℕ => (n:ℝ)^4*
    (p.cost (G.U i n) (p.fit T) - reduced p T)) atTop (𝓝 (G.leading i/G.s i^4)) := by
  have hj := pin_old_limit (G.ends i) (G.growth i) (G.grade i) (G.proj i)
  rw [G.common] at hj
  have h := hj.mul ((G.ratio i).pow 4)
  unfold leading D
  rw [div_eq_mul_inv,← inv_pow]
  apply h.congr'
  filter_upwards with n
  have := (G.M i n).hn
  unfold reduced
  field_simp
end Family
end Wits.Gaussian.Spline

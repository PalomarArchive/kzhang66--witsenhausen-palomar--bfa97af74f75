/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11NoLinear

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

def en (p : Parameters) (S : ℝ → ℝ) := ∫ x, (S x-x)^2 ∂p.source

theorem en_nonneg (p : Parameters) (S : ℝ → ℝ) : 0 ≤ en p S :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem bounded_en (hb : band p) (hc : p.cost A h ≤ p.optimum + 1) :
    en p A ≤ 800 := by
  have h0 : p.k^2 * en p A ≤ p.cost A h :=
    le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))
  have h1 : p.optimum ≤ p.k^2 * 5^2 := by
    rw [← hb.1]
    exact (cost_lower p.Kpos p.zero_policy.1).trans_eq p.zero_policy.2
  have h2 : p.k^2 ≤ 0.5^2 := pow_le_pow_left₀ p.hk.le hb.2.2 _
  have h3 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.1) hb.2.1 2) (en_nonneg p A)
  linarith

theorem same_source {q : Parameters} (hp : band p) (hq : band q) : q.source = p.source := by
  simp only [source,hp.1,hq.1]

theorem switch_cost {q : Parameters} (hp : band p) (hq : band q) (A h : ℝ → ℝ) :
    p.cost A h = q.cost A h + (p.k^2-q.k^2) * en q A := by
  unfold cost J en
  rw [same_source hp hq]
  ring

theorem transfer_cost {q : Parameters} {ε : ℝ} (hp : band p) (hq : band q)
    (hA : Admissible p.source A h) (hopt : p.cost A h = p.optimum)
    (hε : ε ≤ 1) (hc : q.cost T g < q.optimum + ε) :
    p.cost T g ≤ p.optimum + ε + |p.k^2-q.k^2| * (800 + en p A) := by
  have h1 : q.optimum ≤ q.cost A h :=
    cost_lower q.Kpos (by rw [same_source hp hq];exact hA)
  have h2 := bounded_en hq (hc.le.trans (by linarith))
  have h3 := mul_le_mul (le_abs_self (p.k^2-q.k^2)) h2 (en_nonneg q T) (abs_nonneg _)
  have h4 : q.k^2-p.k^2 ≤ |p.k^2-q.k^2| := by rw [abs_sub_comm];apply le_abs_self
  have h5 := mul_le_mul_of_nonneg_right h4 (en_nonneg p A)
  linarith [switch_cost hp hq T g,switch_cost hq hp A h]

theorem band_limit {q : ℕ → Parameters} {ε : ℕ → ℝ} {V D : ℕ → ℝ → ℝ}
    (hp : band p) (hq : ∀ n, band (q n))
    (hk : Tendsto (fun n => (q n).k) atTop (𝓝 p.k))
    (hε : Tendsto ε atTop (𝓝 0))
    (ha : ∀ n, Admissible (q n).source (V n) (D n))
    (hc : ∀ n, (q n).cost (V n) (D n) < (q n).optimum + ε n) :
    Tendsto (fun n => p.cost (V n) (D n)) atTop (𝓝 p.optimum) := by
  obtain ⟨r,_,ht,ho⟩ := p.optimum_attained
  have hu := (hε.const_add p.optimum).add
    (((hk.pow 2).const_sub (p.k^2)).abs.mul_const (800+en p (p.T r)))
  simp only [sub_self,abs_zero,zero_mul,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards with n
    have hh := ha n
    rw [same_source hp (hq n)] at hh
    exact cost_lower p.Kpos hh
  filter_upwards [hε.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with n hn
  exact transfer_cost hp (hq n) ht ho (le_of_lt hn) (hc n)

end Wits.Gaussian.V11

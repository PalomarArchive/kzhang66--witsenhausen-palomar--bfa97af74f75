/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13StageUpper
public import Wits.StageNoise

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Expansion
open Parameters Wide TableBound Transfer Stage Trace Gain
open Real (log exp)
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
variable {p : Parameters} {w x y a b d c u v t s k r h z η : ℝ} {T S : ℝ → ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
def cut (p : Parameters) := clipped p (omega p) (Fin.tau (root p))

theorem tau_limit (hk : Tendsto (fun n => (P n).k) atTop (𝓝 0)) :
    Tendsto (fun n => Fin.tau (root (P n))) atTop (𝓝 0) :=
  small_log.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (diverges hk).1)

theorem cut_ok (hk : Tendsto (fun n => (P n).k) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, let p := P n; (Set.range (cut p)).Finite ∧
      Admissible p.source (cut p) (p.fit (cut p)) ∧
      p.cost (cut p) (p.fit (cut p))/p.k^2 ≤ term p+Fin.tau (root p)/2+riskCap (omega p)/p.k^2 := by
  filter_upwards [formula hk, (diverges hk).1.eventually
    (eventually_ge_atTop (4:ℝ))] with n hn hl
  have ht := (Fin.tau_info (show 0 < root (P n) by linarith) (by nlinarith)).1
  exact ⟨finite_alphabet _ hn.1 _,clipped_upper _ hn.1 ht⟩

theorem cut_upper (hk : Tendsto (fun n => (P n).k) atTop (𝓝 0)) :
    upperAt (fun n => (P n).cost (cut (P n)) ((P n).fit (cut (P n)))/(P n).k^2 - term (P n)) (2/3) := by
  intro r hr
  obtain ⟨v,hv,hv'⟩ := exists_between hr
  filter_upwards [cut_ok hk,price hk v hv,(tau_limit hk).eventually
    (gt_mem_nhds (by linarith : 0 < r-v))] with n hn h1 h2
  linarith only [hn.2.2,h1,h2,hv']

theorem cut_near (hk : Tendsto (fun n => (P n).k) atTop (𝓝 0))
    (hl : lowerAt (fun n => bill (P n)) (2/3)) :
    nearOpt P (fun n => cut (P n)) (fun n => (P n).fit (cut (P n))) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r hr
    filter_upwards [cut_ok hk] with n hn
    exact hr.trans_le (div_nonneg (sub_nonneg.mpr (cost_lower (P n).Kpos hn.2.1)) (P n).Kpos.le)
  intro r hr
  filter_upwards [hl (2/3-r/2) (by linarith),cut_upper hk (2/3+r/2) (by linarith)] with n h1 h2
  rw [sub_div]
  unfold bill at h1
  linarith
end Wits.Gaussian.V13.Expansion

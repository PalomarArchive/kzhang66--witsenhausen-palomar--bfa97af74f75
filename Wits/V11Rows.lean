/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11ThirdRisk

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

structure Rows (K : ℝ) (D : ℕ → ℝ → ℝ) (Q : ℝ → ℝ) : Prop where
  pos : 0 < K
  nn : ∀ n v, 0 ≤ D n v
  analytic : ∀ n v, AnalyticAt ℝ (D n) v
  final : ∀ v, AnalyticAt ℝ Q v
  values : moving D Q
  first : moving (fun n => deriv (D n)) (deriv Q)
  second : moving (fun n => deriv (deriv (D n))) (deriv (deriv Q))
  third : moving (fun n => deriv (deriv (deriv (D n)))) (deriv (deriv (deriv Q)))


variable {D : ℕ → ℝ → ℝ} {k : ℕ → ℕ} {u v : ℕ → ℝ}
theorem Rows.closed (s : Rows K D Q) (hk : Tendsto k atTop atTop)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (ho : ∀ n, Opt K (D (k n)) (u n) (v n)) : Opt K Q x y := by
  intro w
  have hc : Tendsto (fun _ : ℕ => w) atTop (𝓝 w) := tendsto_const_nhds
  exact le_of_tendsto_of_tendsto ((((hv.sub hu).pow 2).const_mul K).add (s.values hk hv))
    ((((hc.sub hu).pow 2).const_mul K).add (s.values hk hc)) (.of_forall fun n => ho n w)

theorem Rows.cluster (s : Rows K D Q) (hk : Tendsto k atTop atTop)
    (hu : Tendsto u atTop (𝓝 x)) (ho : ∀ n, Opt K (D (k n)) (u n) (v n)) :
    ∃ y, Opt K Q x y ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 y) := by
  let C := K*(0-x)^2+Q 0+1
  have hc : ∀ᶠ n in atTop, row K (D (k n)) (u n) 0 ≤ C :=
    ((((hu.const_sub 0).pow 2).const_mul K).add (s.values hk (tendsto_const_nhds (x := 0)))).eventually_le_const
      (lt_add_one _)
  let M := C/K + (|x|+1) + 1
  have hM : ∀ᶠ n in atTop, v n ∈ Icc (-M) M := by
    filter_upwards [hc,hu.abs.eventually_le_const (lt_add_one _)] with n hn hn'
    have hv : (v n-u n)^2 ≤ C/K := by
      apply (le_div_iff₀ s.pos).mpr
      have h := (ho n 0).trans hn
      unfold row at h
      linarith [s.nn (k n) (v n)]
    unfold M
    constructor <;> nlinarith [sq_nonneg (v n-u n-1),sq_nonneg (v n-u n+1),
      le_abs_self (u n),neg_le_abs (u n)]
  obtain ⟨y,_,φ,hφ,hv⟩ := isCompact_Icc.tendsto_subseq' hM.frequently
  exact ⟨y,s.closed (hk.comp hφ.tendsto_atTop) (hu.comp hφ.tendsto_atTop) hv
    (fun n => ho (φ n)),φ,hφ,hv⟩

theorem Rows.confine (s : Rows K D Q) (hI : IsOpen I)
    (ho : ∀ v, Opt K Q x v → v ∈ I) :
    ∀ᶠ nx : ℕ × ℝ in (atTop ×ˢ 𝓝 x), ∀ v, Opt K (D nx.1) nx.2 v → v ∈ I := by
  by_contra he
  obtain ⟨w,hw,hf⟩ := frequently_iff_seq_forall.mp (not_eventually.mp he)
  push_neg at hf
  choose v hv hn using hf
  obtain ⟨y,hy,φ,_,hl⟩ := s.cluster (tendsto_fst.comp hw) (tendsto_snd.comp hw) hv
  obtain ⟨n,h⟩ := (hl.eventually (hI.mem_nhds (ho y hy))).exists
  exact hn (φ n) h

end Wits.Gaussian.V11

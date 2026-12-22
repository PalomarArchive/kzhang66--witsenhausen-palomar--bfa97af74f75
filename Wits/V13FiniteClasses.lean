/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.WideNormalize

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Fin
open Parameters Wide TableBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
variable {p : Parameters} {w x y a b d c u v t ℓ k A q : ℝ} {T h : ℝ → ℝ} {P : Set ℝ}

structure Criteria (h : ℝ → ℝ) (k ℓ d A : ℝ) (P : Set ℝ) : Prop where
  meas : Measurable h
  fc : ∀ v, riskFinite h v
  cont : Continuous (R h)
  pk : 0 < k
  hp : 0 < ℓ
  diam : 2*ℓ < d
  small : 2*k*A < ℓ^2*TableBound.Q (d/2)
  closed : IsClosed P
  low : ∀ x ∈ P, R h x ≤ k*A

def cluster (P : Set ℝ) (ℓ u : ℝ) := P ∩ Icc (u-ℓ) (u+ℓ)

variable (H : Criteria h k ℓ d A P)
include H

theorem alternatives (hu : u ∈ P) (hv : v ∈ P) :
    |u-v| < ℓ ∨ d < |u-v| := by
  apply Wits.Broad.separate H.hp.le (Q_nn _) (H.low _ hu) (H.low _ hv)
    (overlap H.meas (H.fc _) (H.fc _)) (by linarith only [H.small])
  intro hd
  exact measureReal_mono (Ici_subset_Ici.mpr (by linarith : |u-v|/2 ≤ d/2))

theorem cluster_iff (hu : u ∈ P) :
    v ∈ cluster P ℓ u ↔ v ∈ P ∧ |u-v| < ℓ := by
  constructor
  · rintro ⟨hv,h1,h2⟩
    exact ⟨hv,(alternatives H hu hv).resolve_right (by
      have e : |u-v| ≤ ℓ := abs_le.mpr ⟨by linarith,by linarith⟩
      linarith [H.diam,H.hp])⟩
  rintro ⟨hv,hv'⟩
  exact ⟨hv,by linarith [(abs_lt.mp hv').2],by linarith [(abs_lt.mp hv').1]⟩

theorem cluster_self (hu : u ∈ P) : u ∈ cluster P ℓ u :=
  (cluster_iff H hu).mpr ⟨hu,by simpa using H.hp⟩

theorem cluster_eq (hu : u ∈ P) (hv : v ∈ P) (huv : |u-v| < ℓ) :
    cluster P ℓ u = cluster P ℓ v := by
  ext x
  rw [cluster_iff H hu,cluster_iff H hv]
  constructor
  · rintro ⟨hx,hx'⟩
    exact ⟨hx,Wits.Broad.near_trans H.diam.le (by rwa [abs_sub_comm] : |v-u| < ℓ)
      hx' (alternatives H hv hx)⟩
  rintro ⟨hx,hx'⟩
  exact ⟨hx,Wits.Broad.near_trans H.diam.le huv hx' (alternatives H hu hx)⟩

theorem cluster_min (hu : u ∈ P) :
    ∃ x ∈ cluster P ℓ u, IsMinOn (R h) (cluster P ℓ u) x :=
  (isCompact_Icc.inter_left H.closed).exists_isMinOn ⟨u,cluster_self H hu⟩ H.cont.continuousOn
end Wits.Gaussian.V13.Fin

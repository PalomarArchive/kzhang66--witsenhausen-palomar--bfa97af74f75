/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11JumpTest

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

variable {D Bn : ℕ → ℝ → ℝ}

structure Switch (K : ℝ) (Q : ℝ → ℝ) (x a b : ℝ) : Prop where
  lt : a < b
  low : Opt K Q x a
  high : Opt K Q x b
  two : ∀ v, Opt K Q x v → v = a ∨ v = b
  regL : deriv (inverseState K Q) a ≠ 0
  regR : deriv (inverseState K Q) b ≠ 0

theorem Rows.localize (s : Rows K D Q) (hI : IsOpen I) (ho : ∀ v, Opt K Q x v → v ∈ I) :
    ∃ d > 0, ∀ᶠ n in atTop, ∀ y, |y-x| < d → ∀ v, Opt K (D n) y v → v ∈ I := by
  obtain ⟨P,hP,U,hU,h⟩ := eventually_prod_iff.mp (s.confine hI ho)
  obtain ⟨d,hd,hsub⟩ := Metric.eventually_nhds_iff.mp hU
  refine ⟨d,hd,?_⟩
  filter_upwards [hP] with n hn
  exact fun y hy => h hn (hsub (by rwa [Real.dist_eq]))

theorem Rows.midpoint (s : Rows K D Q) (hs : Switch K Q x a b)
    (hb : ∀ n y, Last K (D n) y (Bn n y)) {z : ℝ} (hz : a < z) (hz' : z < b)
    {e : ℝ} (he : 0 < e) :
    ∃ d > 0, ∀ᶠ n in atTop, ∀ y, |y-x| < d →
      Bn n y ≠ z ∧ (jumpAt (Bn n) y → beforeVal (Bn n) y < z ∧ z < Bn n y ∧
        |beforeVal (Bn n) y-a| < e ∧ |Bn n y-b| < e) := by
  obtain ⟨l,hl,hl',hlc⟩ := s.chart hs.regL (lt_min he (sub_pos.mpr hz))
  obtain ⟨r,hr,hr',hrc⟩ := s.chart hs.regR (lt_min he (sub_pos.mpr hz'))
  let L := Ioo (a-l) (a+l)
  let U := Ioo (b-r) (b+r)
  have h1 (t) (ht : t ∈ L) : t < z ∧ |t-a| < e := by
    rw [abs_lt]
    have hh := lt_min_iff.mp hl'
    constructor
    · linarith [ht.2]
    constructor <;> linarith [ht.1,ht.2]
  have h2 (t) (ht : t ∈ U) : z < t ∧ |t-b| < e := by
    rw [abs_lt]
    have hh := lt_min_iff.mp hr'
    constructor
    · linarith [ht.1]
    constructor <;> linarith [ht.1,ht.2]
  have h3 (t) (ht : Opt K Q x t) : t ∈ L ∪ U := by
    rcases hs.two t ht with rfl|rfl
    · exact Or.inl ⟨by linarith,by linarith⟩
    exact Or.inr ⟨by linarith,by linarith⟩
  obtain ⟨d,hd,hf⟩ := s.localize (isOpen_Ioo.union isOpen_Ioo) h3
  refine ⟨d,hd,?_⟩
  filter_upwards [hf,hlc,hrc] with n hn hnl hnr
  have hc : Continuous (D n) := continuous_iff_continuousAt.mpr fun y => (s.analytic n y).continuousAt
  intro y hy
  have hh := hn y hy
  have hu := hh _ (hb n y).1
  constructor
  · exact hu.elim (fun h => (h1 _ h).1.ne) (fun h => (h2 _ h).1.ne')
  intro hj
  obtain ⟨hlo,hhi⟩ := jump_straddles s.pos hc (hb n) hnl hnr
    (fun t h => (h1 t h).1) (fun t h => (h2 t h).1) hh hj
  have hv : beforeVal (Bn n) y ∈ L ∪ U :=
    hh _ (least_trace s.pos hc (fun t => (hb n t).1) y).1
  refine ⟨hlo,hhi,?_,?_⟩
  · exact (h1 _ (hv.resolve_right fun h => (not_lt.mpr hlo.le) (h2 _ h).1)).2
  exact (h2 _ (hu.resolve_left fun h => (not_lt.mpr hhi.le) (h1 _ h).1)).2

end Wits.Gaussian.V11

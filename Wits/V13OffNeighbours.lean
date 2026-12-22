/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13OffStationary

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline.Off
open Parameters Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

namespace Branch
variable {H : Branch p a b} {L r : ℕ → ℕ} {M : ∀ n, Mesh a b (L n)} {X : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

theorem neighbours (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n)) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ i < L n, i+1 < L n →
      |(M n).width (i+1)-(M n).width i| < c/(L n:ℝ) := by
  apply all_cells hl hg
  intro k r x _ Z
  let j := fun n => if r n+1 < L (k n) then r n+1 else r n
  have hi (n) : j n < L (k n) := by unfold j;split;assumption;exact Z.index n
  have hz : H.Zoom (L := L ∘ k) (fun n => M (k n)) j x := by
    refine ⟨Z.many,Z.equal,hi,Z.base,?_⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le Z.approach Z.approach_right
    · intro n
      simp only [j]
      split
      · exact ((M (k n)).inc _ (Z.index n)).le
      exact le_rfl
    intro n
    simp only [j]
    split
    · exact le_rfl
    exact ((M (k n)).inc _ (Z.index n)).le
  have ht := (hz.scale.sub Z.scale).abs
  rw [sub_self,abs_zero] at ht
  filter_upwards [ht.eventually_lt_const hc] with n hn hi'
  simp only [Function.comp_apply,j,if_pos hi'] at hn
  have hm := (M (k n)).hn
  rwa [lt_div_iff₀' (by positivity),← abs_of_nonneg (Nat.cast_nonneg (L (k n)) : (0:ℝ) ≤ _),
    ←abs_mul,mul_sub]

theorem diagonal_margin (hl : Tendsto L atTop atTop) (hg : ∀ n, H.graded (M n)) :
    ∃ c > 0, ∀ᶠ n in atTop, ∀ i < L n, ∀ s : Bool,
      c/(L n:ℝ) < (M n).width i*H.margin (M n) i s := by
  let F := fun v => 1/H.ρ v*(H.w v*(1/6))
  have hf : ContinuousOn F (Icc a b) :=
    (continuousOn_const.div H.dens_cont (fun _ h => (H.dens_pos _ h).ne')).mul
      (H.wc.mul continuousOn_const)
  obtain ⟨v,hv,hf'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr H.ab.le) hf
  have hp : 0 < F v := by
    have := H.dens_pos v hv
    have := H.wp hv
    unfold F
    positivity
  refine ⟨F v/2,half_pos hp,?_⟩
  apply all_cells hl hg
  intro k r x _ Z
  apply eventually_all.mpr
  intro s
  have ht := Z.scale.mul (Z.margin_limit s)
  have hj : F v/2 < F x := (half_lt_self hp).trans_le (hf' Z.base)
  filter_upwards [ht.eventually_const_lt hj] with n hn
  have hm := (M (k n)).hn
  rw [div_lt_iff₀' (by positivity),←mul_assoc]
  exact hn
end Branch
end Wits.Gaussian.Spline.Off

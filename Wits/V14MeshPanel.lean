/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14MeshRise

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Spline Central
open Function
variable {p : Parameters} {a b l t v x y q ε c : ℝ} {S T P : ℝ → ℝ}
variable {n i j m : ℕ} {M : Mesh a b n} {H : Branch p a b}

theorem to_panel (ha : M.affine P) (hr : rising M P) :
    Panel a b (P a) (P b) (clampPanel a b P) (meshCuts M) := by
  have hm := (rise_on_mesh ha hr).monotoneOn
  refine ⟨fun _ _ hx => hm (clamp_mem M.ab.le _) (clamp_mem M.ab.le _)
    (max_le_max le_rfl (min_le_min le_rfl hx)),?_,?_,?_⟩
  · intro x hx
    rw [clampPanel,max_eq_left ((min_le_right b x).trans hx)]
  · intro x hx
    rw [clampPanel,min_eq_left hx,max_eq_right M.ab.le]
  intro l t hl hlt ht he
  obtain ⟨i,hi,hu⟩ := mesh_cell M hl hlt ht he
  let v := (P (M.edge (i+1))-P (M.edge i))/(M.edge (i+1)-M.edge i)
  refine ⟨P (M.edge i)-v*M.edge i,v,fun x hx => ?_⟩
  have hx' := hu (Ioo_subset_Icc_self hx)
  rw [clamp_on P (M.subset hi hx'),affine_mesh ha hi hx',V13.Inverse.secant]
  unfold v
  ring

theorem pin_panel (hp : H.pinned {a,b} M P) (hr : rising M P) :
    Panel a b (H.T a) (H.T b) (clampPanel a b P) (meshCuts M) ∧
      (∫ x in Ioc a b, panelLoss p H.T H.T (clampPanel a b P) x) =
        p.cost P (p.fit H.T) - p.cost H.T (p.fit H.T) := by
  constructor
  · have hs := to_panel hp.2.1 hr
    rw [hp.2.2.1 a (by simp),hp.2.2.1 b (by simp)] at hs
    exact hs
  rw [← integral_Icc_eq_integral_Ioc,← (H.pin_cost hp).2]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  rw [panelLoss,rowGap,clamp_on P hx]
  rfl

end Wits.Gaussian.V14

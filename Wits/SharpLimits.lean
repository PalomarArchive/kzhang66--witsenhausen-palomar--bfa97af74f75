/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpWeights

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}
open Central
variable {i : Bool} {c : jumps T} {C : Finset (jumps T)} {r e b : ℝ}

theorem dilate {g : ℝ → ℝ} {w z : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hw : 0 ≤ w) (hg : g 0 = 0)
    (h : Tendsto (fun r => g r/r^n) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun r => g (r*w)/r^n) (𝓝[>] 0) (𝓝 (z*w^n)) := by
  rcases hw.eq_or_lt with hx|hx
  · simp only [← hx,mul_zero,hg,zero_div,zero_pow hn]
    exact tendsto_const_nhds
  have he : Tendsto (fun r => r*w) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).mul_const w
    exact eventually_mem_nhdsWithin.mono fun r hr => mul_pos (show 0 < r from hr) hx
  apply ((h.comp he).mul_const (w^n)).congr'
  exact .of_forall fun r => by dsimp;rw [mul_pow,←div_div,div_mul_cancel₀ _ (pow_ne_zero _ hx.ne')]

def costs (p : Parameters) (T : ℝ → ℝ) (i : Bool) (C : Finset (jumps T)) (r : ℝ) :=
  ∑ c ∈ C, E1 p T c (radQ p T i r c)
def diffs (p : Parameters) (T : ℝ → ℝ) (i : Bool) (C : Finset (jumps T)) (r : ℝ) :=
  ∑ c ∈ C, B1 p T i c (radQ p T i r c)
def subtotal (p : Parameters) (T : ℝ → ℝ) (i : Bool) (C : Finset (jumps T)) :=
  ∑ c ∈ C, priceQ p T i c

theorem costs_limit (ht : T ∈ p.canonical) (i : Bool) (C : Finset (jumps T)) :
    Tendsto (fun r => costs p T i C r / r^2) (𝓝[>] 0)
      (𝓝 (2*p.k^2*subtotal p T i C)) := by
  simp only [costs,subtotal,Finset.mul_sum,Finset.sum_div]
  apply tendsto_finsetSum
  intro c _
  have h1 := dilate (by decide : 2 ≠ 0) (wt_nn p i c) (g := E1 p T c)
    (by simp [E1,loB]) (jump_cost_limit ht c)
  have hd : 0 < dens p c.1 := gaussianPDFReal_pos _ _ _ p.Vpos
  have hw := width_pos c
  rw [show 2*p.k^2*width c/dens p c.1*wtQ p T i c ^2 =
      2*p.k^2*priceQ p T i c by unfold wtQ priceQ;field_simp] at h1
  exact h1

theorem diffs_limit (ht : T ∈ p.canonical) (i : Bool) (C : Finset (jumps T)) :
    Tendsto (fun r => diffs p T i C r / r) (𝓝[>] 0)
      (𝓝 (2*subtotal p T i C)) := by
  simp only [diffs,subtotal,Finset.mul_sum,Finset.sum_div]
  apply tendsto_finsetSum
  intro c _
  have h1 := dilate (by decide : 1 ≠ 0) (wt_nn p i c) (g := B1 p T i c)
    (z := 2*amp2 p T i c) (by simp [B1,loB]) (by simpa using jump_act_limit ht c i)
  simpa only [pow_one,price_id,radQ,mul_assoc] using h1

end Wits.Gaussian.Sharp

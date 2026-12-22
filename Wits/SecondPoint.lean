/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SecondRate
public import Wits.SecondPack

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Second
open Parameters
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
open Central Trace

variable {p : Parameters} {T : ℝ → ℝ} {c e x y s : ℝ}
def onlyAt (T : ℝ → ℝ) (c : ℝ) :=
  ∀ r ∈ Set.Ioo (-18:ℝ) 18, r ≠ c → T r-leftSignal T r ≤ 1/2

theorem compare (ht : T ∈ p.canonical) (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (hc : c ∈ Set.Ioo (-5.4:ℝ) 5.4) (ho : onlyAt T c) (he : e = 1 ∨ e = -1)
    (hx : 0 < x) (hy : y < 12) (hl : x < y) (hd : y-x ≤ 6) :
    0.0162*(y-x)^2 ≤ Remote.score p T (p.fit T) (c+e*x) + Remote.score p T (p.fit T) (c+e*y) := by
  rcases he with rfl|rfl
  · simp only [one_mul]
    have hj : small T (1/2) (c+x) (c+y) := by
      intro r hr
      exact ho r ⟨by linarith [hc.1,hr.1],by linarith [hc.2,hr.2]⟩ (by linarith [hr.1])
    linarith only [side_pair ht hk hk' (by linarith : c+x < c+y) (by linarith) hj]
  simp only [neg_one_mul]
  have hj : small T (1/2) (c+ -y) (c+ -x) := by
    intro r hr
    exact ho r ⟨by linarith [hc.1,hr.1],by linarith [hc.2,hr.2]⟩ (by linarith [hr.2])
  linarith only [side_pair ht hk hk' (by linarith : c+ -y < c+ -x) (by linarith) hj]

theorem projected {j v : ℤ} (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002)
    (he : e = 1 ∨ e = -1) (hc : |100*(e*c)-(j:ℝ)| ≤ 1)
    (hx : |100*x-(v:ℝ)| ≤ 1) :
    (mass j v:ℝ)/1000000000 ≤ dens p (c+e*x) := by
  have h : |100*(e*c+x)-((j:ℝ)+v)| ≤ 2 := by
    rw [show 100*(e*c+x)-((j:ℝ)+v) = (100*(e*c)-j)+(100*x-v) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hc hx).trans (by norm_num))
  have hr := grid_density hs hs' h
  rcases he with rfl|rfl
  · simpa only [one_mul] using hr
  rw [show c+(-1)*x = -((-1)*c+x) by ring]
  simpa only [dens,gaussianPDFReal,sub_zero,neg_sq] using hr

def fourSide (f : ℝ → ℝ) (s : ℝ) := (f s+f (s+6))+(f (6-s)+f (12-s))

theorem side_bound (ht : T ∈ p.canonical) (hk : 0.1998 ≤ p.k) (hk' : p.k ≤ 0.2002)
    (hs : 4.998 ≤ p.σ) (hs' : p.σ ≤ 5.002)
    (hc : c ∈ Set.Ioo (-5.4:ℝ) 5.4) (ho : onlyAt T c) (he : e = 1 ∨ e = -1)
    {j v : ℤ} {m : ℕ} (hj : |100*(e*c)-(j:ℝ)| ≤ 1)
    (hv : |100*s-(v:ℝ)| ≤ 1) (hr : s ∈ Set.Ioo (0:ℝ) 3) (hm : (m:ℝ)/100 ≤ 6-2*s) :
    rate (perSide j v m) ≤ fourSide (fun x => bill p T (c+e*x)) s := by
  have h1 := compare ht hk hk' hc ho he hr.1 (by linarith [hr.2] : s+6 < 12) (by linarith) (by linarith)
  have h2 := compare ht hk hk' hc ho he (by linarith [hr.2] : 0 < 6-s) (by linarith [hr.1] : 12-s < 12)
    (by linarith) (by linarith)
  have h3 := compare ht hk hk' hc ho he hr.1 (by linarith [hr.1] : 6-s < 12) (by linarith [hr.2]) (by linarith [hr.1])
  unfold perSide fourSide bill
  apply packing (nonnegative ..) (nonnegative ..) (nonnegative ..) (nonnegative ..)
    (projected hs hs' he hj hv)
  · apply projected hs hs' he hj
    push_cast;rw [show 100*(s+6)-((v:ℝ)+600) = 100*s-v by ring];exact hv
  · apply projected hs hs' he hj
    push_cast;rw [show 100*(6-s)-(600-(v:ℝ)) = -(100*s-v) by ring,abs_neg];exact hv
  · apply projected hs hs' he hj
    push_cast;rw [show 100*(12-s)-(1200-(v:ℝ)) = -(100*s-v) by ring,abs_neg];exact hv
  · linarith only [h1]
  · linarith only [h2]
  linarith only [h3,pow_le_pow_left₀ (by positivity) hm 2]

end Wits.Gaussian.Second

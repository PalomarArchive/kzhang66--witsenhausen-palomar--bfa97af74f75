/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.DensityLimits
public import Wits.RiskJet

@[expose] public section
/- Lemma 2.1. Local convergence in C² is written as local uniform
   convergence of the function and of its first two continuous derivatives.
   All properties refer to the same strictly increasing subsequence. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Wits.Gaussian.Parameters
open Search
set_option maxHeartbeats 1000000
variable (p : Parameters)

def minimum (h : ℝ → ℝ) (x : ℝ) := sInf (range (row (p.k^2) (R h) x))
def excess (h : ℝ → ℝ) (x v : ℝ) := row (p.k^2) (R h) x v - p.minimum h x

theorem minimum_eq (r : Bits) (x : ℝ) :
    p.minimum (p.d r) x = row (p.k^2) (R (p.d r)) x (p.T r x) := by
  apply IsLeast.csInf_eq
  refine ⟨mem_range_self _,?_⟩
  rintro _ ⟨v,rfl⟩
  exact (p.signal_last r x).1 v

theorem local_min {s : ℕ → Bits} {r : Bits}
    (hr : Loc (fun n => R (p.d (s n))) (R (p.d r))) :
    Loc (fun n => p.minimum (p.d (s n))) (p.minimum (p.d r)) := by
  intro M ε hε
  filter_upwards [hr (2*M+p.D) ε hε] with n hn
  intro x hx
  have hl (v : Bits) : |p.T v x| ≤ 2*M+p.D := (p.decoded_bound v x).trans (by linarith)
  have h1 := (p.signal_last r x).1 (p.T (s n) x)
  have h2 := (p.signal_last (s n) x).1 (p.T r x)
  rw [p.minimum_eq,p.minimum_eq,abs_lt]
  unfold row at *
  constructor
  · linarith only [h1,(abs_lt.mp (hn _ (hl (s n)))).1]
  · linarith only [h2,(abs_lt.mp (hn _ (hl r))).2]

def Loc2 (f : ℕ → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) :=
  ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x v, |x| ≤ M → |v| ≤ M →
    |f n x v-g x v| < ε

theorem local_excess {s : ℕ → Bits} {r : Bits}
    (hr : Loc (fun n => R (p.d (s n))) (R (p.d r))) :
    Loc2 (fun n => p.excess (p.d (s n))) (p.excess (p.d r)) := by
  intro M ε hε
  filter_upwards [hr M (ε/2) (by positivity), p.local_min hr M (ε/2) (by positivity)] with n hn hm
  intro x v hx hv
  have ha := abs_lt.mp (hn v hv)
  have hb := abs_lt.mp (hm x hx)
  unfold excess row
  rw [abs_lt]
  constructor <;> linarith

def smoothTwice (f : ℝ → ℝ) :=
  Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ Continuous (deriv (deriv f))

theorem decoded_smooth (s : Bits) : smoothTwice (R (p.d s)) := by
  have hp : 0 ≤ 2*(p.σ+1) := by have := p.hs;positivity
  have hd : Continuous (p.d s) := trial_cont p.σ (profile s)
  have hg (y : ℝ) : |p.d s y| ≤ 2*|y|+2*(p.σ+1) := trial_bound p.hs (profile s) y
  have hj := p.risk_jets.2.comp ((show Continuous (fun _ : ℝ => s) from continuous_const).prodMk continuous_id)
  exact ⟨risk_smooth hd hp hg,fun v => (risk_second hd hp hg v).differentiableAt,by simpa only [Function.comp_def,id_eq] using hj⟩
def LocC2 (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ) :=
  (∀ n, smoothTwice (F n)) ∧ smoothTwice G ∧ Loc F G ∧
    Loc (fun n => deriv (F n)) (deriv G) ∧
    Loc (fun n => deriv (deriv (F n))) (deriv (deriv G))

theorem local_risk {s : ℕ → Bits} {r : Bits} (ht : Tendsto s atTop (𝓝 r)) :
    LocC2 (fun n => R (p.d (s n))) (R (p.d r)) := by
  have hc : Continuous (Function.uncurry (fun t => R (p.d t))) :=
    p.risk_joint.comp ((profile_cont.comp continuous_fst).prodMk continuous_snd)
  exact ⟨fun _ => p.decoded_smooth _,p.decoded_smooth _,on_compact (f := fun t => R (p.d t)) hc ht,
    on_compact (f := fun s => deriv (R (p.d s))) p.risk_jets.1 ht,
    on_compact (f := fun s => deriv (deriv (R (p.d s)))) p.risk_jets.2 ht⟩

def fit (S : ℝ → ℝ) := post (p.source.map S)
def obs (S : ℝ → ℝ) := density (p.source.map S)

theorem lemma_2_1 :
    (∃ T d, Admissible p.source T d ∧ p.cost T d = p.optimum) ∧
    ∀ (S h : ℕ → ℝ → ℝ), (∀ n, Admissible p.source (S n) (h n)) →
      Tendsto (fun n => p.cost (S n) (h n)) atTop (𝓝 p.optimum) →
    ∃ (k : ℕ → ℕ) (T : ℝ → ℝ), StrictMono k ∧
      Admissible p.source T (p.fit T) ∧ p.cost T (p.fit T) = p.optimum ∧
      Tendsto (fun n => p.mse (S (k n)) (h (k n)) T (p.fit T)) atTop (𝓝 0) ∧
      Loc (fun n => p.obs (S (k n))) (p.obs T) ∧
      Loc (fun n => deriv (p.obs (S (k n)))) (deriv (p.obs T)) ∧
      Loc (fun n => p.fit (S (k n))) (p.fit T) ∧
      Loc (fun n => deriv (p.fit (S (k n)))) (deriv (p.fit T)) ∧
      LocC2 (fun n => R (p.fit (S (k n)))) (R (p.fit T)) ∧
      Loc (fun n => p.minimum (p.fit (S (k n)))) (p.minimum (p.fit T)) ∧
      Loc2 (fun n => p.excess (p.fit (S (k n)))) (p.excess (p.fit T)) := by
  constructor
  · obtain ⟨r,_,ha,ho⟩ := p.optimum_attained
    exact ⟨_,_,ha,ho⟩
  intro S h ha hc
  obtain ⟨k,s,r,hk,ht,hf,hd,hw⟩ := p.extract_descriptions ha hc
  obtain ⟨had,hu,hl⟩ := p.decoded r
  have ho := le_antisymm (hu.trans hf.le) hl
  have he : p.fit (p.T r) = p.d r := (p.optimal_receiver ho).symm
  have he' (n) : p.fit (S (k n)) = p.d (s n) := (hd n).symm
  obtain ⟨hs,hv⟩ := p.near_pairs (S := S ∘ k) (h := h ∘ k) ht hw
  have hj : Tendsto (fun n => p.cost (S (k n)) (h (k n))) atTop (𝓝 (p.cost (p.T r) (p.d r))) := by
    rw [ho]
    exact hc.comp hk.tendsto_atTop
  have hm := p.energy_limit (S := S ∘ k) (h := h ∘ k) (fun n => ha (k n)) had hj hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := local_densities (S := S ∘ k) (fun n => (ha (k n)).sig) had.sig hs
  have hr := p.local_risk ht
  refine ⟨k,p.T r,hk,he.symm ▸ had,?_,?_,h₁,h₂,h₃,h₄,?_⟩
  · rw [he,ho]
  · rw [he];exact hm
  · simp_rw [he',he]
    exact ⟨hr,p.local_min hr.2.2.1,p.local_excess hr.2.2.1⟩
end Wits.Gaussian.Parameters

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PointProbes

@[expose] public section
/- Extract a joint limit of a retained stream and a signal value.
   No optimizer or uniqueness assumption is fixed beforehand. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters.ProbeData
open Search Grid Intervals
set_option maxHeartbeats 270000
variable {p : Parameters} (w : p.ProbeData)

theorem included {s : Bits} (hs : p.F s = p.optimum) (q : ℕ) :
    trunc (w.e.width q) s ∈ retained w.e q := by
  apply retained_trunc
  apply w.e.pass_best
  unfold Data.best
  rw [w.obj]
  exact (p.best_iff s).mpr hs

theorem retained_ne (q : ℕ) : (retained w.e q).Nonempty := by
  obtain ⟨s,hs,_⟩ := p.optimum_attained
  exact ⟨_,w.included hs q⟩

theorem prefix_limit {q : ℕ → ℕ} (hq : StrictMono q) {s : ℕ → Bits} {r : Bits}
    (hs : ∀ i, s i ∈ retained w.e (q i)) (hr : Tendsto s atTop (𝓝 r)) :
    p.F r = p.optimum := by
  have h := w.e.pass_limit hq.tendsto_atTop hr (fun i => (hs i).2)
  unfold Data.best at h
  rw [w.obj] at h
  exact (p.best_iff r).mp h

variable {w} {x y : ℝ} (b : w.Probes x y)
namespace Probes
def survivors (i) := retained w.e (b.q i)
def S (z : ℕ → ℚ) (i) (s : Bits) := w.S (b.q i) s (z i)
def H (i) (s : Bits) := w.h (b.q i) s y

theorem S_cluster {z : ℕ → ℚ}
    (hz : ∀ i, x-2*pad i < (z i:ℝ) ∧ (z i:ℝ) < x+2*pad i)
    (hm : ∀ i, p.missed (w.N (b.q i)) (z i)) :
    Cluster (p.optVals x) b.survivors (b.S z) := by
  obtain ⟨hu,ht⟩ := probe_bounds hz
  intro k s hk hs
  let B := 2*(|x|+2)+w.B
  let f (i : ℕ) := (s i, b.S z (k i) (s i))
  have hf (i : ℕ) : f i ∈ (univ : Set Bits) ×ˢ Icc (-B) B := by
    refine ⟨mem_univ _,abs_le.mp ((w.signal _ _ _ (hs i).1).trans ?_)⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (hu _) (by norm_num)) le_rfl
  obtain ⟨⟨r,a⟩,_,φ,hφ,hl⟩ := (isCompact_univ.prod isCompact_Icc).tendsto_subseq hf
  have hr : Tendsto (s ∘ φ) atTop (𝓝 r) := hl.fst_nhds
  have hv : Tendsto (fun i => b.S z (k (φ i)) (s (φ i))) atTop (𝓝 a) := hl.snd_nhds
  have hq := b.mono.comp (hk.comp hφ)
  have he : Tendsto (fun i => 9*tau (b.q (k (φ i)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (tau_zero.comp hq.tendsto_atTop).const_mul 9
  refine ⟨a,⟨r,w.prefix_limit hq (fun i => hs (φ i)) hr,?_⟩,φ,hφ,hv⟩
  apply p.moving_opt hr (ht.comp (hk.comp hφ).tendsto_atTop) hv he
  intro i
  have hg := w.row _ (s (φ i)) _ ((hu _).trans (b.X (k (φ i)))) (hm _)
  have heq : trunc (w.e.width (b.q (k (φ i)))) (s (φ i)) = s (φ i) := (hs (φ i)).1
  rw [via,heq] at hg
  exact (le_abs_self _).trans hg

theorem receiver_point {s : ℕ → Bits} {r : Bits} (hr : Tendsto s atTop (𝓝 r)) (y : ℝ) :
    Tendsto (fun i => p.d (s i) y) atTop (𝓝 (p.d r y)) := by
  have hf : Continuous (fun t : Bits => (t,y)) := continuous_id.prodMk continuous_const
  have hh := p.d_joint.comp hf
  exact (hh.tendsto r).comp hr

theorem perturb {f g e : ℕ → ℝ} {a : ℝ} (ht : Tendsto g atTop (𝓝 a))
    (hu : Tendsto e atTop (𝓝 0)) (h : ∀ i, |f i-g i| ≤ e i) :
    Tendsto f atTop (𝓝 a) := by
  have h1 := ht.sub hu
  have h2 := ht.add hu
  rw [sub_zero] at h1
  rw [add_zero] at h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
  all_goals
    intro i
    dsimp only
    linarith [(abs_le.mp (h i)).1,(abs_le.mp (h i)).2]

theorem H_cluster : Cluster (p.recVals y) b.survivors b.H := by
  intro k s hk hs
  obtain ⟨r,_,φ,hφ,hr⟩ := isCompact_univ.tendsto_subseq (x := s) (fun i => mem_univ _)
  have hq := b.mono.comp (hk.comp hφ)
  refine ⟨p.d r y,⟨r,w.prefix_limit hq (fun i => hs (φ i)) hr,rfl⟩,φ,hφ,?_⟩
  refine perturb (receiver_point hr y) (tau_zero.comp hq.tendsto_atTop) ?_
  intro i
  have hg := w.localH _ (s (φ i)) y (b.Y (k (φ i)))
  have heq : trunc (w.e.width (b.q (k (φ i)))) (s (φ i)) = s (φ i) := (hs (φ i)).1
  rw [via,heq] at hg
  exact hg
end Probes
end Wits.Gaussian.Parameters.ProbeData

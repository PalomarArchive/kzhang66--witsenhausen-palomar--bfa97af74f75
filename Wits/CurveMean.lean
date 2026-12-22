/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.CurveIntegral

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Spline
open Parameters Central
set_option maxHeartbeats 3000000
variable {a b x y z t u v c B : ℝ} {n i j : ℕ} {p : Parameters} {f g h P T : ℝ → ℝ}

def zone := Icc (-(1:ℝ)/2) (1/2)
def avg (f : ℝ → ℝ) := ∫ z in (-(1:ℝ)/2)..(1/2), f z
theorem zone_ii (hf : ContinuousOn f zone) : IntervalIntegrable f volume (-(1:ℝ)/2) (1/2) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : -(1:ℝ)/2 ≤ 1/2)]
  exact hf

theorem avg_mean (hf : ContinuousOn f zone) : ∃ z ∈ zone, avg f = f z := by
  have hn : zone.Nonempty := ⟨0,by norm_num [zone]⟩
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn hn hf
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn hn hf
  have h1 := intervalIntegral.integral_mono_on (by norm_num : -(1:ℝ)/2 ≤ 1/2)
    (intervalIntegrable_const (c := f u)) (zone_ii hf) (fun _ h => hmin h)
  have h2 := intervalIntegral.integral_mono_on (by norm_num : -(1:ℝ)/2 ≤ 1/2)
    (zone_ii hf) (intervalIntegrable_const (c := f v)) (fun _ h => hmax h)
  rw [intervalIntegral.integral_const,smul_eq_mul,show (1:ℝ)/2-(-1/2) = 1 by norm_num,one_mul] at h1 h2
  have hr := (isPreconnected_Icc.image f hf).ordConnected.out (mem_image_of_mem _ hu)
    (mem_image_of_mem _ hv) (show avg f ∈ Icc (f u) (f v) from ⟨h1,h2⟩)
  obtain ⟨z,hz,he⟩ := hr
  exact ⟨z,hz,he.symm⟩

theorem subseq_limit {d : ℕ → ℝ} (h : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ Tendsto (fun n => d (k (m n))) atTop (𝓝 x)) :
    Tendsto d atTop (𝓝 x) := by
  apply tendsto_def.mpr
  intro s hs
  by_contra hn
  have hf : ∃ᶠ n in atTop, d n ∉ s := not_eventually.mp hn
  choose k hk hk' using fun n : ℕ => (hf.and_eventually (eventually_ge_atTop n)).exists
  obtain ⟨m,_,he⟩ := h k (tendsto_atTop_mono hk' tendsto_id)
  obtain ⟨n,hh⟩ := (he.eventually hs).exists
  exact hk _ hh

theorem avg_limit {F : ℕ → ℝ → ℝ} (hc : ∀ n, ContinuousOn (F n) zone)
    (hf : ContinuousOn f zone)
    (h : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ (z : ℕ → ℝ), (∀ n, z n ∈ zone) →
      ∀ t ∈ zone, Tendsto z atTop (𝓝 t) → Tendsto (fun n => F (k n) (z n)) atTop (𝓝 (f t))) :
    Tendsto (fun n => avg (F n)) atTop (𝓝 (avg f)) := by
  choose z hz he using fun n => avg_mean ((hc n).sub hf)
  apply subseq_limit
  intro k hk
  obtain ⟨t,ht,m,hm,hz'⟩ := isCompact_Icc.tendsto_subseq (x := z ∘ k) (fun n => hz _)
  refine ⟨m,hm.tendsto_atTop,?_⟩
  have hs := h (k ∘ m) (hk.comp hm.tendsto_atTop) (z ∘ k ∘ m) (fun _ => hz _) _ ht hz'
  have hh := hf.continuousWithinAt ht |>.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hz',.of_forall (fun n => hz _)⟩)
  have hl := (hs.sub hh).add_const (avg f)
  rw [sub_self,zero_add] at hl
  apply hl.congr'
  filter_upwards with n
  change F (k (m n)) (z (k (m n))) - f (z (k (m n))) + avg f = avg (F (k (m n)))
  have h0 : avg (F (k (m n)) - f) = F (k (m n)) (z (k (m n))) - f (z (k (m n))) := he _
  rw [← h0]
  unfold avg
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (zone_ii (hc _)) (zone_ii hf),sub_add_cancel]

end Wits.Gaussian.Spline

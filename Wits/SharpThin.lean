/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpExchange

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}

def thin (s : ℝ) := (Filter.comap (Prod.fst : ℝ × ℝ → ℝ) (𝓝[>] 0)) ⊓
  𝓟 {z | z.2 ∈ loB s z.1}

theorem thin_mem (s : ℝ) : ∀ᶠ z in thin s, z.2 ∈ loB s z.1 :=
  eventually_inf_principal.mpr (.of_forall fun _ h => h)
theorem thin_t (s : ℝ) : Tendsto Prod.fst (thin s) (𝓝[>] 0) :=
  tendsto_comap.mono_left inf_le_left

theorem thin_bounds (s : ℝ) :
    Tendsto Prod.snd (thin s) (𝓝[<] s) ∧
    Tendsto (fun z => z.2+z.1) (thin s) (𝓝[≥] s) := by
  have h0 := (thin_t s).mono_right nhdsWithin_le_nhds
  have h1 : Tendsto Prod.snd (thin s) (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun z => s-z.1) (thin s) (𝓝 s) by simpa using h0.const_sub s)
      tendsto_const_nhds ((thin_mem s).mono (fun _ hz => hz.1)) ((thin_mem s).mono fun _ hz => hz.2.le)
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨h1,(thin_mem s).mono fun _ hz => hz.2⟩,
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h1.add h0,?_⟩⟩
  filter_upwards [thin_mem s] with z hz using show s ≤ z.2+z.1 by linarith [hz.1]

theorem thin_uniform {s : ℝ} {P : ℝ × ℝ → Prop} (hp : ∀ᶠ z in thin s, P z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u ∈ loB s t, P (t,u) := by
  rw [thin,eventually_inf_principal,eventually_comap] at hp
  exact hp.mono fun t h u hu => h (t,u) rfl hu

theorem thin_average {s b : ℝ} {G : ℝ → ℝ → ℝ}
    (hi : ∀ᶠ t in 𝓝[>] (0:ℝ), IntegrableOn (G t) (loB s t))
    (hh : Tendsto (fun z => G z.1 z.2) (thin s) (𝓝 b)) :
    Tendsto (fun t => (∫ u in loB s t, G t u)/t) (𝓝[>] 0) (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε/2 := by linarith
  filter_upwards [eventually_mem_nhdsWithin,hi,thin_uniform (Metric.tendsto_nhds.mp hh (ε/2) he')]
    with t ht hi' hb
  have ht' : 0 < t := ht
  have hm : volume.real (loB s t) = t := by
    rw [loB,Real.volume_real_Ico,show s-(s-t)=t by ring,max_eq_left ht'.le]
  have hn : volume (loB s t) < ⊤ := measure_Ico_lt_top
  have h : ‖∫ u in loB s t, (G t u-b)‖ ≤ ε/2 * volume.real (loB s t) := by
    apply norm_setIntegral_le_of_norm_le_const hn
    intro u hu
    rw [← dist_eq_norm]
    exact (hb u hu).le
  rw [integral_sub hi' ((integrableOn_const (ne_of_lt hn))),setIntegral_const,smul_eq_mul,
    hm,Real.norm_eq_abs] at h
  rw [Real.dist_eq,div_sub' ht'.ne',abs_div,abs_of_pos ht',div_lt_iff₀ ht']
  nlinarith

end Wits.Gaussian.Sharp

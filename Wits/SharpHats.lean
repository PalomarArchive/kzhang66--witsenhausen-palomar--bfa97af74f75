/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpTriangle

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

def topQ (p : Parameters) (T : ℝ → ℝ) (i : Bool) (c : jumps T) (η : ℝ) :=
  dens p c.1*amp2 p T i c+η
def fallQ (p : Parameters) {T : ℝ → ℝ} (c : jumps T) (η : ℝ) :=
  dens p c.1*(2*p.k^2*width c)-η
def hats (p : Parameters) (T : ℝ → ℝ) (i : Bool) (C : Finset (jumps T)) (η t x : ℝ) :=
  ∑ c ∈ C, triangle (t*topQ p T i c η) (fallQ p c η) c.1 x
def areas (p : Parameters) (T : ℝ → ℝ) (i : Bool) (C : Finset (jumps T)) (η : ℝ) :=
  ∑ c ∈ C, topQ p T i c η ^2 / fallQ p c η

theorem hats_nn (p : Parameters) (T : ℝ → ℝ) (i : Bool) (C : Finset (jumps T))
    (η t x : ℝ) : 0 ≤ hats p T i C η t x := Finset.sum_nonneg fun _ _ => le_max_left _ _
theorem fall_zero (p : Parameters) (c : jumps T) : 0 < fallQ p c 0 := by
  have hd : 0 < dens p c.1 := gaussianPDFReal_pos _ _ _ p.Vpos
  have hw := width_pos c
  have hk := p.Kpos
  rw [fallQ,sub_zero];positivity

theorem hats_limit (ht : T ∈ p.canonical) (i : Bool) (C : Finset (jumps T)) :
    areas p T i C 0 ≤ rate p T i/4 := by
  have h := (jumps_summable ht i).sum_le_tsum C (fun c _ => price_nn p i c)
  have hk := p.Kpos
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2/p.k^2 by positivity)
  unfold rate
  apply le_trans _ (div_le_div_of_nonneg_right h' (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum,Finset.sum_div,areas]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro c _
  have hd : 0 < dens p c.1 := gaussianPDFReal_pos _ _ _ p.Vpos
  have hw := width_pos c
  simp only [topQ,fallQ,add_zero,sub_zero,priceQ]
  field_simp [p.hk.ne']
  ring

theorem choose_hats (ht : T ∈ p.canonical) (i : Bool) (C : Finset (jumps T))
    (hb : 0 < b) : ∃ η > 0, (∀ c ∈ C, 0 < fallQ p c η) ∧
      areas p T i C η < rate p T i/4+b := by
  have h1 : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ c ∈ C, 0 < fallQ p c η := by
    rw [eventually_all_finset]
    intro c _
    have h : Continuous (fallQ p c) := by unfold fallQ;fun_prop
    exact ((h.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_const_lt (fall_zero p c)
  have hc : ContinuousAt (areas p T i C) 0 := by
    unfold areas
    apply tendsto_finsetSum
    intro c _
    exact ContinuousAt.div (by unfold topQ;fun_prop) (by unfold fallQ;fun_prop) (fall_zero p c).ne'
  have h2 := (hc.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).eventually_lt_const
    ((hats_limit ht i C).trans_lt (lt_add_of_pos_right _ hb))
  obtain ⟨η,hη,hη',h3⟩ := (eventually_mem_nhdsWithin.and (h1.and h2)).exists
  exact ⟨η,hη,hη',h3⟩

theorem hats_area {η t : ℝ} (i : Bool) (hη : 0 < η) (ht : 0 < t)
    (hf : ∀ c ∈ C, 0 < fallQ p c η) :
    Integrable (hats p T i C η t) ∧ (∫ x, hats p T i C η t x) = areas p T i C η*t^2 := by
  have hh (c : jumps T) : 0 ≤ t*topQ p T i c η := mul_nonneg ht.le (add_nonneg
    (mul_nonneg (gaussianPDFReal_nonneg ..) (dist_min ..)) hη.le)
  have h1 := fun c hc => (triangle_area (hh c) (hf c hc) c.1).1
  refine ⟨integrable_finsetSum C h1,?_⟩
  unfold hats areas
  rw [integral_finsetSum _ h1,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c hc
  rw [(triangle_area (hh c) (hf c hc) c.1).2]
  ring

end Wits.Gaussian.Sharp

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpBudget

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

def competition (p : Parameters) (T : ℝ → ℝ) (e : ℝ) := {y : ℝ |
  ∃ S d, Admissible p.source S d ∧ p.obs S = p.obs T ∧ delta p S d ≤ e ∧
    y = p.act S d T (p.fit T)}
def M (p : Parameters) (T : ℝ → ℝ) (e : ℝ) := sSup (competition p T e)
def ratio (p : Parameters) (T : ℝ → ℝ) (e : ℝ) := M p T e ^4/e
theorem members (ht : T ∈ p.canonical) (he : 0 ≤ e) : (competition p T e).Nonempty :=
  ⟨_,T,p.fit T,ht.1,rfl,by rwa [delta,ht.2.1,sub_self],rfl⟩
theorem comp_nonneg (hx : x ∈ competition p T e) : 0 ≤ x := by
  obtain ⟨S,d,_,_,_,rfl⟩ := hx
  exact le_max_of_le_left (Real.sqrt_nonneg _)
theorem comp_fourth (ht : T ∈ p.canonical) (he : e ≤ 1) (hx : x ∈ competition p T e) :
    x^4 ≤ factor p*e := by
  obtain ⟨S,d,ha,hc,hd,rfl⟩ := hx
  have hg : Observe.gap p S T = 0 := by
    rw [Observe.gap,same_law ha ht.1 hc]
    simp [distance]
  have h := fourth_control ha ht.1 ht.2.1 (hd.trans he)
  rw [hg,add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left hd (positive p).2.2.le)
theorem fourth_inv (hx : 0 ≤ x) (hu : x^4 ≤ u) : x ≤ Real.sqrt (Real.sqrt u) := by
  have hh := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hu)
  rwa [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq hx] at hh
theorem comp_bdd (ht : T ∈ p.canonical) (he : e ≤ 1) : BddAbove (competition p T e) :=
  ⟨_,fun _ hx => fourth_inv (comp_nonneg hx) (comp_fourth ht he hx)⟩
theorem ratio_upper (ht : T ∈ p.canonical) (he : 0 < e)
    (h : ∀ x ∈ competition p T e, x^4 ≤ b*e) : ratio p T e ≤ b := by
  have hn := members ht he.le
  have hb : 0 ≤ b*e := by
    obtain ⟨x,hx⟩ := hn;exact (by positivity : 0 ≤ x^4).trans (h x hx)
  have h1 : M p T e ≤ Real.sqrt (Real.sqrt (b*e)) :=
    csSup_le hn (fun x hx => fourth_inv (comp_nonneg hx) (h x hx))
  have h2 : 0 ≤ M p T e := by
    obtain ⟨x,hx⟩ := hn
    exact (comp_nonneg hx).trans (le_csSup
      (show BddAbove (competition p T e) from ⟨_,fun x hx => fourth_inv (comp_nonneg hx) (h x hx)⟩) hx)
  rw [ratio,div_le_iff₀ he]
  have h3 := pow_le_pow_left₀ h2 h1 4
  rwa [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt hb,← pow_mul] at h3
theorem ratio_cap (ht : T ∈ p.canonical) :
    ∀ᶠ e in 𝓝[>] 0, ratio p T e ≤ factor p := by
  filter_upwards [eventually_mem_nhdsWithin,
    (nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one) : Iio 1 ∈ 𝓝[>] (0:ℝ))] with e he hu
  exact ratio_upper ht he (fun _ hx => comp_fourth ht (show e < 1 from hu).le hx)

end Wits.Gaussian.Sharp

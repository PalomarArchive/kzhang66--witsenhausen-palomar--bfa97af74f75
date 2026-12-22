/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V14AffineValues

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Fine Central Search V13.Design
variable {p : Parameters} {T S H : ℝ → ℝ} {K : Set ℝ}
variable {a b t w ε δ : ℝ} {C : Finset ℝ}
variable {α x : ℝ} {I : Set ℝ}
open V13.Design.Mesh
variable {U Hs : ℕ → ℝ → ℝ} {D : ℕ → Finset ℝ} {F : ℝ → ℝ}
variable {M : ℕ → ℕ} {B z : ℝ}
variable {m : ℕ} {P : (ℝ → ℝ) → Prop}

theorem lower_value (hP : ∀ S, Monotone S → P S)
    (hb : ∀ T ∈ p.canonical, Integrable (Mesh.weight p T) → B < coeff p T) :
    ∀ᶠ m in atTop, B < scaledValue p P m := by
  by_contra hn
  have h1 (n : ℕ) := ((not_eventually.mp hn).and_eventually
    (eventually_ge_atTop (n+1))).exists
  choose M hM hN using h1
  have hm : Tendsto M atTop atTop := tendsto_atTop_mono hN (tendsto_add_atTop_nat 1)
  choose U H D ha hd _ _ he using fun n => affine_competitor p
    ((Nat.succ_pos n).trans_le (hN n)) hP n
  have hg : ∀ n, scale p M U H n < B + η n := fun n =>
    lt_of_lt_of_le (he n) (add_le_add_left (not_lt.mp (hM n)) _)
  have hu : ∀ᶠ n in atTop, scale p M U H n ≤ B+1 := by
    filter_upwards [eta_lim.eventually_lt_const zero_lt_one] with n h
    exact (hg n).le.trans (add_le_add_right h.le _)
  obtain ⟨k,T,hk,s,_,hi,hg'⟩ := extract_pieces ha hm (.of_forall hd) hu
  obtain ⟨b,h1,h2⟩ := exists_between (hb _ s.opt hi)
  obtain ⟨n,hh,he'⟩ := ((hg' b h2).and (hk.tendsto_atTop.eventually
    (eta_lim.eventually_lt_const (sub_pos.mpr h1)))).exists
  linarith only [hg (k n),hh,he']

def minimalW (p : Parameters) (T : ℝ → ℝ) :=
  T ∈ p.canonical ∧ ∀ V ∈ p.canonical, coeff p T ≤ coeff p V

theorem attain_mass (hu : upperDesign p) (hP : ∀ S, Monotone S → P S) :
    ∃ T, minimalW p T := by
  let M : ℕ → ℕ := fun n => n+1
  have hm : Tendsto M atTop atTop := tendsto_add_atTop_nat 1
  choose U H D ha hd _ _ he using fun n => affine_competitor p (Nat.succ_pos n) hP n
  have hu' (V) (hv : V ∈ p.canonical) (b : ℝ) (hb : coeff p V < b) :
      ∀ᶠ n in atTop, scale p M U H n < b := by
    obtain ⟨c,hc,hc'⟩ := exists_between hb
    filter_upwards [hm.eventually (upper_value hu hP hv hc),
      eta_lim.eventually_lt_const (sub_pos.mpr hc')] with n h1 h2
    exact (he n).trans (by change scaledValue p P (M n) + η n < b;linarith only [h1,h2])
  obtain ⟨V,hV⟩ := Gain.canonical_exists p
  obtain ⟨k,T,hk,s,_,_,hg⟩ := extract_pieces ha hm (.of_forall hd)
    ((hu' V hV _ (lt_add_one _)).mono fun _ hh => hh.le)
  refine ⟨T,s.opt,?_⟩
  intro W hW
  by_contra! h
  obtain ⟨b,h1,h2⟩ := exists_between h
  obtain ⟨n,hn,hn'⟩ := ((hg b h2).and (hk.tendsto_atTop.eventually (hu' W hW b h1))).exists
  exact not_lt.mpr hn.le hn'

theorem value_limit (hu : upperDesign p) (hP : ∀ S, Monotone S → P S)
    (ht : minimalW p T) :
    Tendsto (scaledValue p P) atTop (𝓝 (coeff p T)) :=
  tendsto_order.mpr ⟨fun _ h => lower_value hP (fun V hv _ => h.trans_le (ht.2 V hv)),
    fun _ h => upper_value hu hP ht.1 h⟩

end Wits.Gaussian.V14

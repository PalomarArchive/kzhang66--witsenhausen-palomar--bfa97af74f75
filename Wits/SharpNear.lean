/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpHats

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 360000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}
open Central
variable {i : Bool} {c : jumps T} {C : Finset (jumps T)} {r e b : ℝ}

abbrev Trip := ℝ × ℝ × ℝ
def valQ (p : Parameters) (T : ℝ → ℝ) (i : Bool) (y : Trip) :=
  dens p y.1 * dist2 i (p.fit T) y.2.1 y.2.2

def locate (p : Parameters) (T : ℝ → ℝ) (i : Bool) (C : Finset (jumps T))
    (δ η t : ℝ) (y : Trip) :=
  charge p T y.1 y.2.2 ≠ 0 ∨ |y.2.1-y.2.2| < δ ∨
  t*valQ p T i y < charge p T y.1 y.2.1 ∨
  ∃ c ∈ C, opposite c y.2.1 y.2.2 ∧ valQ p T i y < topQ p T i c η ∧
    fallQ p c η < dens p y.1*(2*p.k^2*width c)

theorem valQ_cont (ht : T ∈ p.canonical) (i : Bool) : Continuous (valQ p T i) := by
  have hd : Continuous (dens p) := by unfold dens gaussianPDFReal;fun_prop
  exact (hd.comp continuous_fst).mul ((dist_cont ht i).comp continuous_snd)

theorem located (ht : T ∈ p.canonical) {δ η : ℝ} (hd : 0 < δ) (he : 0 < η)
    (hx : ∀ c : jumps T, x = c.1 → c ∈ C) (hu : u ∈ closure (range T))
    (hv : v ∈ closure (range T)) : locate p T i C δ η 0 (x,u,v) := by
  unfold locate
  dsimp only
  by_cases hv' : charge p T x v = 0
  · right
    by_cases h : u = v
    · left;simpa [h]
    right
    rcases (charge_nn ht x u).eq_or_lt with hh|hh
    · right
      have h1 : u = leftSignal T x ∧ v = T x ∨ u = T x ∧ v = leftSignal T x := by
        rcases contact_end ht hu hh.symm with h1|h1 <;> rcases contact_end ht hv hv' with h2|h2
        · exact False.elim (h (h1.trans h2.symm))
        · exact .inl ⟨h1,h2⟩
        · exact .inr ⟨h1,h2⟩
        exact False.elim (h (h1.trans h2.symm))
      have hl : leftSignal T x < T x := by
        have hm : leftSignal T x ≤ T x := by
          apply csSup_le (nonempty_Iio.image _)
          rintro _ ⟨w,hw,rfl⟩;exact (target ht).inc.monotone (le_of_lt hw)
        exact hm.lt_of_ne (fun he' => h (by rcases h1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact
          (by first | exact he' | exact he'.symm)))
      let c : jumps T := ⟨x,hl⟩
      refine ⟨c,hx c rfl,?_,?_,sub_lt_self _ he⟩
      · rcases h1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .inr ⟨hl,hl⟩
        exact .inl ⟨hl,hl⟩
      rcases h1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · unfold valQ topQ amp2
        dsimp only [c]
        rw [dist_swap];exact lt_add_of_pos_right _ he
      exact lt_add_of_pos_right _ he
    exact .inl (by rwa [zero_mul])
  exact .inl hv'

end Wits.Gaussian.Sharp

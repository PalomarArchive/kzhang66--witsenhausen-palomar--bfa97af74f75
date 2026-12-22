/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RationalRisk

@[expose] public section
/- Evaluate every rational signal at a cell centre, then choose the
   least rational minimizer. Both minima are over explicit finite sets. -/
open Set
namespace Wits.Gaussian.Quad
open Search Grid Cutoff
set_option maxHeartbeats 1300000

def signals (m n : ℕ) : Finset ℚ :=
  (Finset.Icc (-(Int.ofNat m*(Int.ofNat n+1))) (Int.ofNat m*(Int.ofNat n+1))).image
    (fun j : ℤ => ((j:ℚ)/((n:ℚ)+1))/2)

theorem signals_eq (m n : ℕ) : signals m n = nodes m n := rfl
theorem nonempty (m n : ℕ) : (signals m n).Nonempty := ⟨_,nodes_zero _ _⟩

def cheapest (m n : ℕ) (f : ℚ → ℚ) :=
  ((signals m n).image f).min' ((nonempty m n).image f)

theorem selected_nonempty (m n : ℕ) (f : ℚ → ℚ) :
    ((signals m n).filter (fun u => f u = cheapest m n f)).Nonempty := by
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp
    (Finset.min'_mem _ ((nonempty m n).image f))
  exact ⟨u,Finset.mem_filter.mpr ⟨hu,he⟩⟩

def chooseSignal (m n : ℕ) (f : ℚ → ℚ) :=
  ((signals m n).filter (fun u => f u = cheapest m n f)).min' (selected_nonempty _ _ _)

theorem chooseSignal_ok (m n : ℕ) (f : ℚ → ℚ) :
    chooseSignal m n f ∈ nodes m n ∧ ∀ u ∈ nodes m n, f (chooseSignal m n f) ≤ f u := by
  obtain ⟨h,he⟩ := Finset.mem_filter.mp (Finset.min'_mem _ (selected_nonempty m n f))
  change f (chooseSignal m n f) = cheapest m n f at he
  refine ⟨h,?_⟩
  intro u hu
  rw [he]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem f hu)

def tolerance (q : ℕ) := Machine.delta q / 100
theorem tolerance_cast (q : ℕ) : (tolerance q:ℝ) = Parameters.tau q := by
  unfold tolerance
  push_cast
  rw [Machine.delta_eq];rfl
theorem tolerance_pos (q : ℕ) : 0 < tolerance q := by unfold tolerance Machine.delta;positivity
def center (n : ℕ) (j : ℤ) : ℚ := ((j:ℚ)+1/2)/(n+1)/8
def costs (k : ℚ) (q m l n : ℕ) (v : ℤ → ℚ) (j : ℤ) :=
  fun u => rowPrice k m l v (center n j) u (tolerance q)
def action (k : ℚ) (q m l n : ℕ) (v : ℤ → ℚ) (j : ℤ) :=
  chooseSignal m n (costs k q m l n v j)
def estimate (k : ℚ) (q m l n : ℕ) (v : ℤ → ℚ) (j : ℤ) :=
  costs k q m l n v j (action k q m l n v j)

theorem row_costs (p : Parameters) {k : ℚ} (hk : (k:ℝ) = p.k)
    (q m l n : ℕ) (v : ℤ → ℚ) (j : ℤ) (u : ℚ) :
    |(costs k q m l n v j u:ℝ) - row (p.k^2) (R (table m l v)) ((mid n j:ℝ)/8) u| ≤
      Parameters.tau q := by
  have h := rowPrice_ok (k := k) (tolerance_pos q) m l v (center n j) u
  rw [hk,tolerance_cast,show (center n j:ℝ) = (mid n j:ℝ)/8 by simp [center,mid]] at h
  exact h
end Wits.Gaussian.Quad

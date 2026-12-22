/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Prescribed

@[expose] public section
/- L1075. Evaluate the cost of each actual rounded entry and clip the
   difference from its cell's estimated minimum. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Grid Cutoff
set_option maxHeartbeats 1000000
variable (p : Parameters)

def estimated (m N n : ℕ) (s : Bits) (d A : ℝ → ℝ) (j : ℕ) :=
  if p.includedAt m N j then
    let a := down n (row (p.k^2) (R d) (p.x j) (p.labelValue m N n s j))
    max (min 1 ((a:ℝ)-A (p.x j))) 0
  else 0

def subtotal (m N n : ℕ) (s : Bits) (d A : ℝ → ℝ) :=
  ∑ j ∈ Finset.range N, p.family.tests.weight j * p.estimated m N n s d A j

theorem subtotal_nn (m N n : ℕ) (s : Bits) (d A : ℝ → ℝ) :
    0 ≤ p.subtotal m N n s d A := by
  refine Finset.sum_nonneg fun j _ => mul_nonneg (p.family.tests.weight_pos _).le ?_
  unfold estimated
  split
  · exact le_max_right _ _
  exact le_rfl

theorem subtotal_rat (m N n : ℕ) (s : Bits) (d : ℝ → ℝ) {A : ℝ → ℝ}
    (ha : RationalStep A) : ∃ t : ℚ, p.subtotal m N n s d A = t := by
  have hh (j) : ∃ v : ℚ, p.estimated m N n s d A j = v := by
    obtain ⟨u,hu⟩ := ha.rat (p.x j)
    unfold estimated
    split
    · refine ⟨max (min 1 (down n (row (p.k^2) (R d) (p.x j)
        (p.labelValue m N n s j))-u)) 0,?_⟩
      simp [hu]
    exact ⟨0,by simp⟩
  choose v hv using hh
  refine ⟨∑ j ∈ Finset.range N, (1/2:ℚ)^(j+1+⌈(p.family.tests.x j)^2⌉₊) * v j,?_⟩
  simp [subtotal,hv,Tests.weight]

theorem price_bound {m N n j : ℕ} {τ : ℝ}
    (hm : p.D+1 ≤ (m:ℝ)/8) (hn : p.modulus m * mesh n ≤ τ)
    (ht : p.modulus m * m * (1/2:ℝ)^N ≤ τ) (hj : p.includedAt m N j)
    {r s : Bits} (hrs : rank r (2*N^2) = rank s (2*N^2))
    {d A S : ℝ → ℝ} (hd : Observation p.σ m N τ r d)
    (ha : p.StateData m τ r d A S)
    (a : ℚ) (h1 : |(a:ℝ) - row (p.k^2) (R d) (p.x j) (p.labelValue m N n s j)| ≤ τ) :
    |max (min 1 ((a:ℝ)-A (p.x j))) 0 - min 1 (p.family.tests.gap (profile r) j
      (p.family.tests.V r j))| ≤ 10*τ := by
  let b : ℝ := p.labelValue m N n s j
  let v := p.family.tests.V r j
  let x := p.x j
  let z := row (p.k^2) (R d) x b
  let C := row (p.k^2) (R (p.d r)) x
  obtain ⟨hb,hv,hu⟩ := p.labels_estimate hm hn ht hj hrs
  have h2 : |z-C b| ≤ 2*τ := hd.cost _ _ _ hb
  have h3 : |C b-C v| ≤ 2*τ := (row_signal p.Kpos.le (Nat.cast_nonneg _)
    (by have := p.hs;positivity : 0 ≤ p.σ+1) hj.2 hb hv (trial_cont _ _) (trial_bound p.hs _)).trans hu
  have h4 := (ha.small _ hj.2).2.1
  have h5 := Uniform.penalty h1 h2 h3 h4
  have h6 : 0 ≤ min 1 (C v-p.family.leastRow (profile r) x) :=
    le_min zero_le_one (sub_nonneg.mpr ((p.signal_last r x).1 v))
  change |max (min 1 ((a:ℝ)-A x)) 0 - min 1 (C v-p.family.leastRow (profile r) x)| ≤ _
  rw [← max_eq_left h6]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
    (by rw [sub_self,abs_zero];exact (abs_nonneg _).trans h5) h5)

theorem price_at {m N n j : ℕ} {τ : ℝ}
    (hm : p.D+1 ≤ (m:ℝ)/8) (hn : p.modulus m * mesh n ≤ τ)
    (ht : p.modulus m * m * (1/2:ℝ)^N ≤ τ) (hj : p.includedAt m N j)
    {r s : Bits} (hrs : rank r (2*N^2) = rank s (2*N^2))
    {d A S : ℝ → ℝ} (hd : Observation p.σ m N τ r d)
    (ha : p.StateData m τ r d A S) :
    |p.estimated m N n s d A j-min 1 (p.family.tests.gap (profile r) j
      (p.family.tests.V r j))| ≤ 10*τ := by
  rw [estimated,if_pos hj]
  exact p.price_bound hm hn ht hj hrs hd ha _ ((down_error _ _).trans
    ((le_mul_of_one_le_left (show 0 ≤ mesh n by unfold mesh;positivity) (p.modulus_one m)).trans hn))
end Wits.Gaussian.Parameters

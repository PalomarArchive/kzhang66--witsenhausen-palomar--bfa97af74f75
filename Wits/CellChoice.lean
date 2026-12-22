/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SignalGrid

@[expose] public section
/- L1063–1071. Finite row estimates, including uniformity in all
   extensions, the 5 and 9 multipliers, and the growth of the signal. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Grid Cutoff
set_option maxHeartbeats 950000
variable (p : Parameters)
theorem one_excess_bound (r : Bits) {x v : ℝ} (he : p.gap r x v ≤ 1) :
    |v| ≤ 2*|x| + p.D + 1/p.k := by
  have hd : 0 < p.D := p.family.hd
  have hk := p.hk
  have hl := p.family.at_signal (profile r) x
  change row (p.k^2) (R (p.d r)) x (p.T r x) ≤ p.k^2*(x^2+p.D^2) at hl
  change row (p.k^2) (R (p.d r)) x v-row (p.k^2) (R (p.d r)) x (p.T r x) ≤ 1 at he
  rw [add_assoc]
  apply growth p.Kpos (R_nn _ _) (by positivity)
  have hb : p.k^2*(1/p.k)^2 = 1 := by field_simp
  have hh : 0 ≤ p.k^2*p.D*(1/p.k) := by positivity
  generalize 1/p.k = t at hb hh ⊢
  linarith only [he,hl,hb,hh]

def modulus (m : ℕ) := H (p.k^2) m (p.σ+1)
theorem modulus_one (m : ℕ) : 1 ≤ p.modulus m :=
  H_one p.Kpos.le (Nat.cast_nonneg _) (by have := p.hs;positivity)

theorem small_cell {m : ℕ} (hm : 0 < m) (n : ℕ) {x : ℝ} (hx : |x| ≤ (m:ℝ)/8) :
    let c := (mid n (cell m n (8*x)):ℝ)/8
    |c| ≤ (m:ℝ)/8 ∧ |c-x| ≤ mesh n := by
  have h : |8*x| ≤ m := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)];linarith
  obtain ⟨h1,h2⟩ := mid_correct (n := n) hm h
  intro c
  unfold c
  constructor
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
    exact div_le_div_of_nonneg_right h1 (by norm_num)
  rw [abs_le] at h2 ⊢
  have hh : 0 ≤ mesh n := by unfold mesh;positivity
  constructor <;> linarith [h2.1,h2.2]

theorem accurate_choice {m n N : ℕ} {τ : ℝ} (hm : p.D ≤ (m:ℝ)/8)
    (ht : 0 < τ) (ht' : 9*τ ≤ 1) (hn : p.modulus m * mesh n ≤ τ)
    (d : ℝ → ℝ) {c : ℝ} (hc : |c| ≤ (m:ℝ)/8)
    (f : ℚ → ℚ) (b : ℚ) (hb : b ∈ nodes m n)
    (hf : ∀ v ∈ nodes m n, |(f v:ℝ)-row (p.k^2) (R d) c v| ≤ τ)
    (hbest : ∀ v ∈ nodes m n, f b ≤ f v) :
      ∀ r, Observation p.σ m N τ r d → ∀ x : ℝ, |x| ≤ (m:ℝ)/8 → |c-x| ≤ mesh n →
        |(f b:ℝ)-row (p.k^2) (R d) x b| ≤ 2*τ ∧
        |(f b:ℝ)-p.family.leastRow (profile r) x| ≤ 5*τ ∧
        p.gap r x b ≤ 9*τ ∧ |(b:ℝ)| ≤ 2*|x|+p.D+1/p.k := by
  intro r ho x hx hcx
  have hh : 0 ≤ p.modulus m := zero_le_one.trans (p.modulus_one m)
  have hh' := (mul_le_mul_of_nonneg_left hcx hh).trans hn
  have hu (v : ℚ) (hv : v ∈ nodes m n) :=
    state_estimate p.Kpos.le p.hs ho hc hx (nodes_bound hv) hh' (hf v hv)
  have hv : |p.T r x| ≤ (m:ℝ)/2 := by linarith [p.decoded_bound r x,abs_nonneg x]
  obtain ⟨g,hg,hg'⟩ := nodes_cover n hv
  have ht1 := row_signal p.Kpos.le (Nat.cast_nonneg _) (show 0 ≤ p.σ+1 by have := p.hs;positivity)
    hx (nodes_bound hg) hv (trial_cont _ _) (trial_bound p.hs (profile r))
  have hj : |row (p.k^2) (R (p.d r)) x g - p.family.leastRow (profile r) x| ≤ τ :=
    ht1.trans ((mul_le_mul_of_nonneg_left (hg'.trans (half_le_self
      (show 0 ≤ mesh n by unfold mesh;positivity))) hh).trans hn)
  let I := {v // v ∈ nodes m n}
  let C (v : I) := row (p.k^2) (R (p.d r)) x v.val
  have hl (v : I) : p.family.leastRow (profile r) x ≤ C v := (p.signal_last r x).1 _
  obtain ⟨ha,hv'⟩ := Uniform.grid_min C (fun v => (f v.val:ℝ)) ⟨b,hb⟩ ⟨g,hg⟩ ht.le
    (fun v => (hu _ v.property).2) hl (fun v => Rat.cast_le.mpr (hbest _ v.property))
    (sub_le_iff_le_add'.mp ((le_abs_self _).trans hj))
  have hj' : p.gap r x b ≤ 9*τ := hv'
  exact ⟨(hu b hb).1,ha,hj',p.one_excess_bound r (hj'.trans ht')⟩

theorem cell_choice {m n N : ℕ} {τ : ℝ} (hm : p.D ≤ (m:ℝ)/8)
    (ht : 0 < τ) (ht' : 9*τ ≤ 1) (hn : p.modulus m * mesh n ≤ τ)
    (d : ℝ → ℝ) {c : ℝ} (hc : |c| ≤ (m:ℝ)/8) :
    ∃ a b : ℚ, b ∈ nodes m n ∧
      ∀ r, Observation p.σ m N τ r d → ∀ x : ℝ, |x| ≤ (m:ℝ)/8 → |c-x| ≤ mesh n →
        |(a:ℝ)-row (p.k^2) (R d) x b| ≤ 2*τ ∧
        |(a:ℝ)-p.family.leastRow (profile r) x| ≤ 5*τ ∧
        p.gap r x b ≤ 9*τ ∧ |(b:ℝ)| ≤ 2*|x|+p.D+1/p.k := by
  obtain ⟨f,b,hb,hf,hbest⟩ := rational_min (m := m) n
    (fun v => row (p.k^2) (R d) c v) ht
  exact ⟨f b,b,hb,p.accurate_choice hm ht ht' hn d hc f b hb hf hbest⟩
end Wits.Gaussian.Parameters

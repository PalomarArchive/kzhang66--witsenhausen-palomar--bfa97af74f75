/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ShiftWindow

@[expose] public section
/- A global estimate off the central rectangle directly from the two
   tail tests. Either coordinate outside controls both polynomial terms. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Gaussian.Parameters
open Search Cutoff
set_option maxHeartbeats 1200000

theorem loss_envelope {B : ℝ} (hb : 0 ≤ B) {U d T h : ℝ → ℝ}
    (hu : ∀ x, |U x| ≤ 2*|x|+B) (hd : ∀ y, |d y| ≤ 2*|y|+B)
    (ht : ∀ x, |T x| ≤ 2*|x|+B) (hh : ∀ y, |h y| ≤ 2*|y|+B) (x z : ℝ) :
    loss2 U d T h (x,z) ≤ 4*envelope B (1,1)*(1+x^2+z^2) := by
  apply le_trans (b := 4*envelope B (x,z))
  · have h1 := envelope_bound hb hu hd (x,z)
    have h2 := envelope_bound hb ht hh (x,z)
    simp only [loss2,executed] at *
    nlinarith [sq_nonneg (U x+T x),sq_nonneg (d (U x+z)+h (T x+z))]
  rw [← sub_nonneg]
  simp only [envelope,major]
  ring_nf
  positivity

variable (p : Parameters)

theorem source_tail_nn (m : ℕ) (x : ℝ) : 0 ≤ p.srcTail m x :=
  indicator_nonneg (fun _ _ => by positivity) x

theorem noise_tail_nn (m s z : ℝ) : 0 ≤ tail m s z :=
  indicator_nonneg (fun _ _ => sq_nonneg _) z

theorem source_moments {m : ℕ} {x : ℝ} (hx : (m:ℝ)/8 < |x|) :
    1+x^2 ≤ (1+1/p.k^2)*p.srcTail m x := by
  rw [srcTail,indicator_of_mem (show x ∈ {u : ℝ | (m:ℝ)/8 < |u|} from hx)]
  have hs := p.hs
  have hk := p.hk
  have he : 1/p.k^2*(p.k^2*x^2) = x^2 := by field_simp
  have hh : 1 ≤ (3+2*(p.σ+1))^2 := by nlinarith
  rw [add_mul,one_mul,mul_add (1/p.k^2),he]
  linarith only [hh,show 0 ≤ p.k^2*x^2 by positivity,
    show 0 ≤ 1/p.k^2*(3+2*(p.σ+1))^2 by positivity]

theorem noise_moments {m : ℕ} {z : ℝ} (hz : (m:ℝ)/2 < |z|) :
    1+z^2 ≤ tail m (p.σ+1) z := by
  rw [tail,indicator_of_mem (show z ∈ {u : ℝ | (m:ℝ)/2 < |u|} from hz)]
  have h : 1+|z| ≤ Cutoff.W m (p.σ+1) z := by
    unfold Cutoff.W
    linarith [p.hs,abs_nonneg z,Nat.cast_nonneg (α := ℝ) m]
  exact le_trans (b := (1+|z|)^2) (by nlinarith [sq_abs z,abs_nonneg z]) (pow_le_pow_left₀ (by positivity) h 2)

def outsideFactor := 17*(1+1/p.k^2)
theorem outside_one : 1 ≤ p.outsideFactor := by
  unfold outsideFactor
  linarith [show 0 ≤ 1/p.k^2 by positivity]

theorem outside_moments {m : ℕ} {x z : ℝ} (ho : ¬ (|x| ≤ (m:ℝ)/8 ∧ |z| ≤ (m:ℝ)/2)) :
    1+x^2+z^2 ≤ p.outsideFactor*(p.srcTail m x+tail m (p.σ+1) z) := by
  have hu := p.source_tail_nn m x
  have hv := noise_tail_nn m (p.σ+1) z
  have hh : tail m (p.σ+1) z ≤ p.outsideFactor * tail m (p.σ+1) z :=
    le_mul_of_one_le_left hv p.outside_one
  rw [mul_add]
  by_cases hx : |x| ≤ (m:ℝ)/8
  · have hz := not_le.mp (fun hz => ho ⟨hx,hz⟩)
    have he : x^2 ≤ z^2 := by
      rw [← sq_abs x,← sq_abs z]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg x]) 2
    have ha : 2 ≤ p.outsideFactor := by
      unfold outsideFactor
      linarith [show 0 ≤ 1/p.k^2 by positivity]
    linarith only [he,p.noise_moments hz,mul_le_mul_of_nonneg_right ha hv,
      mul_nonneg (zero_le_one.trans p.outside_one) hu]
  have hg := p.source_moments (not_le.mp hx)
  rw [outsideFactor,mul_assoc]
  by_cases hz : |z| ≤ (m:ℝ)/2
  · have he : z^2 ≤ (4*|x|)^2 := by
      rw [← sq_abs z]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    rw [mul_pow,sq_abs] at he
    unfold outsideFactor at hh
    linarith only [he,hg,hv,hh]
  unfold outsideFactor at hh
  linarith only [hg,p.noise_moments (not_le.mp hz),hh,sq_nonneg x]

def tailFactor := 4*envelope p.growthCap (1,1)*p.outsideFactor

theorem cap_nn : 0 ≤ p.growthCap := by
  have hd : 0 < p.D := p.family.hd
  have hk := p.hk
  have hs := p.hs
  unfold growthCap
  positivity

theorem tailFactor_nn : 0 ≤ p.tailFactor := by
  have := p.cap_nn
  have hh := zero_le_one.trans p.outside_one
  simp only [tailFactor,envelope,major]
  positivity

theorem outside_loss {m : ℕ} {x z : ℝ} (ho : ¬ (|x| ≤ (m:ℝ)/8 ∧ |z| ≤ (m:ℝ)/2))
    {U d : ℝ → ℝ} (hu : ∀ x, |U x| ≤ 2*|x|+p.growthCap)
    (hd : ∀ y, |d y| ≤ 2*|y|+p.growthCap) (r : Bits) :
    loss2 U d (p.T r) (p.d r) (x,z) ≤ p.tailFactor*(p.srcTail m x+tail m (p.σ+1) z) := by
  have hs := p.hs
  have hk := p.hk
  have ha : 0 < p.D := p.family.hd
  have ht (x) : |p.T r x| ≤ 2*|x|+p.growthCap :=
    (p.decoded_bound r x).trans (by unfold growthCap;linarith [one_div_pos.mpr hk])
  have hh (y) : |p.d r y| ≤ 2*|y|+p.growthCap :=
    (trial_bound p.hs (profile r) y).trans (by unfold growthCap;linarith [one_div_pos.mpr hk])
  apply (loss_envelope p.cap_nn hu hd ht hh x z).trans
  rw [tailFactor,mul_assoc (4*_) _ _]
  apply mul_le_mul_of_nonneg_left (p.outside_moments ho)
  have := p.cap_nn
  simp only [envelope,major]
  positivity
end Wits.Gaussian.Parameters

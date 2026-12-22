/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.ResolutionWeight

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Resolution
open Parameters Dual Transfer Central
set_option maxHeartbeats 2300000

open TableBound
variable {p : Parameters} {T : ℝ → ℝ} {N i : ℕ} {x a b : ℝ}
theorem wt_segment (p : Parameters) {x a b : ℝ} (h : a ≤ b)
    (ha : |a| ≤ width p*|x| + 2*p.σ) (hb : |b| ≤ width p*|x| + 2*p.σ) :
    (b-a)*bell x ≤ Wt p b-Wt p a := by
  have hh : Wt p a+(∫ t in a..b, w p t) = Wt p b :=
    intervalIntegral.integral_add_adjacent_intervals ((w_cont p).intervalIntegrable _ _)
      ((w_cont p).intervalIntegrable _ _)
  rw [← hh,add_sub_cancel_left]
  have he : (∫ _ in a..b, bell x) ≤ ∫ t in a..b, w p t := by
    apply intervalIntegral.integral_mono_on h intervalIntegrable_const ((w_cont p).intervalIntegrable _ _)
    intro t ht
    have ht' : |t| ≤ width p*|x| + 2*p.σ :=
      abs_le.mpr ⟨(abs_le.mp ha).1.trans ht.1,ht.2.trans (abs_le.mp hb).2⟩
    have h1 : max 0 ((|t|-2*p.σ)/width p) ≤ |x| := by
      apply max_le (abs_nonneg _)
      exact (div_le_iff₀ (width_pos p)).mpr (by linarith)
    have h2 := pow_le_pow_left₀ (le_max_left _ _) h1 2
    rw [sq_abs] at h2
    rw [w,bell_eq,bell_eq]
    apply mul_le_mul_of_nonneg_left _ norm_pos.le
    unfold Quad.shape;rw [Real.exp_le_exp];linarith
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  exact he

def coords (p : Parameters) (T : ℝ → ℝ) (x : ℝ) := Wt p (scaled p T (s*x))
theorem coord_mono (ht : T ∈ p.canonical) : Monotone (coords p T) :=
  fun _ _ h => wt_mono p (scaled_mono ht (mul_le_mul_of_nonneg_left h sp.le))
theorem coord_bd (p : Parameters) (T : ℝ → ℝ) (x : ℝ) : |coords p T x| ≤ box p := wt_bound p _
def span (p : Parameters) (T : ℝ → ℝ) (N i : ℕ) :=
  edgeValue N (box p) (coords p T) (i+1)-edgeValue N (box p) (coords p T) i

theorem coord_local (ht : T ∈ p.canonical) (hi : i < N) (hx : x ∈ cell N i) :
    |scaled p T (s*x)-scaled p T (s*anchor N i)| *bell x ≤ span p T N i := by
  have hn := Nat.zero_lt_of_lt hi
  have h1 := edge_mem (coord_mono ht) (coord_bd p T) hn (inside hx)
  have h2 := edge_mem (coord_mono ht) (coord_bd p T) hn (anchored hi)
  have h0 : |anchor N i| ≤ |x| := by
    rcases anchor_side hi (inside hx) with ⟨ha,hb⟩|⟨ha,hb⟩
    · rwa [abs_of_nonneg ha,abs_of_nonneg (ha.trans hb)]
    rwa [abs_of_nonpos hb,abs_of_nonpos (ha.trans hb),neg_le_neg_iff]
  have h3 (y : ℝ) (hy : |y| ≤ |x|) : |scaled p T (s*y)| ≤ width p*|x| + 2*p.σ := by
    have hh := scaled_envelope ht (s*y)
    rw [abs_mul,abs_of_pos sp] at hh
    have hle := mul_le_mul_of_nonneg_left hy (width_pos p).le
    unfold width at *;linarith only [hh,hle]
  unfold span
  rcases le_total (scaled p T (s*x)) (scaled p T (s*anchor N i)) with hh|hh
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hh)]
    exact (wt_segment p hh (h3 _ le_rfl) (h3 _ h0)).trans (sub_le_sub h2.2 h1.1)
  rw [abs_of_nonneg (sub_nonneg.mpr hh)]
  exact (wt_segment p hh (h3 _ h0) (h3 _ le_rfl)).trans (sub_le_sub h1.2 h2.1)

end Wits.Gaussian.Resolution

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Details

@[expose] public section
/- Qualitative part of action covering: all optimal pairs at once.
   No modulus or claim on the running time is inferred from compactness. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Gaussian.Parameters
open Search
set_option maxHeartbeats 1200000
variable (p : Parameters)

def retained (e : Data) (q : ℕ) := {r | trunc (e.width q) r = r ∧ e.pass q r}

theorem retained_finite (e : Data) (q : ℕ) : (retained e q).Finite := by
  let f := fun r => rank r (e.width q)
  have h : (f '' retained e q).Finite :=
    (finite_Iio (2^(e.width q))).subset (by rintro _ ⟨r,_,rfl⟩;exact rank_bound _ _)
  apply h.of_finite_image
  intro r hr t ht h
  exact hr.1.symm.trans ((trunc_eq h).trans ht.1)

theorem retained_trunc (e : Data) {r : Bits} {q : ℕ} (hr : e.pass q r) :
    trunc (e.width q) r ∈ retained e q := by
  have he := trunc_twice (n := e.width q) r le_rfl
  refine ⟨he,?_⟩
  unfold Data.pass Data.scoreAt
  rw [he]
  exact hr

def loss2 (S h T d : ℝ → ℝ) (w : ℝ × ℝ) :=
  (S w.1-T w.1)^2+(executed S h w-executed T d w)^2

theorem loss2_int {S h T d : ℝ → ℝ} (ha : Admissible p.source S h)
    (ht : Admissible p.source T d) : Integrable (loss2 S h T d) (p.source.prod noise) := by
  apply (((p.energy_integral ha).1.add (p.energy_integral ht).1).const_mul (6/p.k^2+4)).mono'
  · have h1 := ha.sig
    have h2 := ha.recv
    have h3 := ht.sig
    have h4 := ht.recv
    apply Measurable.aestronglyMeasurable
    unfold loss2 executed
    fun_prop
  refine .of_forall fun w => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ loss2 S h T d w from add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact p.energy_comparison _ _ _ _ _

theorem mse_via {S h T d U b : ℝ → ℝ} (ha : Admissible p.source S h)
    (ht : Admissible p.source T d) (hu : Admissible p.source U b) :
    p.mse S h T d ≤ 2*(p.mse S h U b+p.mse T d U b) := by
  have h1 := p.loss2_int ha hu
  have h2 := p.loss2_int ht hu
  have he := integral_mono (p.loss2_int ha ht) ((h1.add h2).const_mul 2)
  simp only [Pi.add_apply,integral_const_mul,integral_add h1 h2] at he
  apply he
  intro w
  simp only [loss2]
  linarith [sq_nonneg (S w.1+T w.1-2*U w.1),
    sq_nonneg (executed S h w+executed T d w-2*executed U b w)]

theorem mse_same {S h T d : ℝ → ℝ} (he : same p.source S h T d) (U b : ℝ → ℝ) :
    p.mse U b S h = p.mse U b T d := by
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually he.1,he.2] with w hw h'
  change loss2 U b S h w = loss2 U b T d w
  simp only [loss2]
  rw [show S w.1 = T w.1 from hw,h']

theorem prefix_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ n ≥ k, ∀ r, p.mse (p.T (trunc n r)) (p.d (trunc n r)) (p.T r) (p.d r) < ε := by
  by_contra! h
  choose k hk r hr using h
  obtain ⟨s,_,φ,hφ,ht⟩ := isCompact_univ.tendsto_subseq (x := r) (fun _ => mem_univ _)
  have he : Tendsto (k ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hk tendsto_id).comp hφ.tendsto_atTop
  have hu := ((p.decoded_mse (trunc_lim ht he)).add (p.decoded_mse ht)).const_mul 2
  rw [zero_add,mul_zero] at hu
  obtain ⟨n,hn⟩ := (hu.eventually (gt_mem_nhds hε)).exists
  exact not_lt_of_ge ((hr (φ n)).trans
    (p.mse_via (p.decoded _).1 (p.decoded _).1 (p.decoded s).1)) hn

theorem decoded_cover (e : Data) (hf : e.F = p.F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in atTop, (retained e q).Finite ∧
       ∀ S h, Admissible p.source S h → p.cost S h = p.optimum →
       ∃ r ∈ retained e q, p.mse (p.T r) (p.d r) S h < ε^2 := by
  obtain ⟨k,hk⟩ := p.prefix_uniform (sq_pos_of_pos hε)
  filter_upwards [e.inc.tendsto_atTop.eventually (eventually_ge_atTop k)] with q hq
  refine ⟨retained_finite _ _,?_⟩
  intro S h ha ho
  obtain ⟨r,he,hp⟩ := (p.tests_iff e hf ha).mp ho
  refine ⟨_,retained_trunc e (hp q),?_⟩
  rw [p.mse_same he]
  exact hk _ hq r

theorem rational_test_cover :
    ∃ e : Data, e.F = p.F ∧ rationalSquare e ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, (retained e q).Finite ∧
       ∀ S h, Admissible p.source S h → p.cost S h = p.optimum →
       ∃ r ∈ retained e q, p.mse (p.T r) (p.d r) S h < ε^2 := by
  obtain ⟨e,hf,hr⟩ := p.score_existence
  exact ⟨e,hf,hr,fun _ hε => p.decoded_cover e hf hε⟩
end Wits.Gaussian.Parameters

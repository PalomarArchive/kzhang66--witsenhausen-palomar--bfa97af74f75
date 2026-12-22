/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Cover

@[expose] public section
/- Uniform qualitative coverage for actual tables, from the growth and
   local estimates of Lemma 4.3. Neither a rate nor a bit model is assumed. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Wits.Gaussian.Parameters
open Search
set_option maxHeartbeats 1080000
variable (p : Parameters)
abbrev Tables := ℕ → Bits → ℝ → ℝ
def via (e : Data) (S : Tables) (n : ℕ) (r : Bits) := S n (trunc (e.width n) r)
structure ApproxTables (e : Data) (S h : Tables) (B : ℝ) : Prop where
  pos : 0 ≤ B
  adm : ∀ n r, Admissible p.source (via e S n r) (via e h n r)
  sig : ∀ n r x, |via e S n r x| ≤ 2*|x|+B
  recv : ∀ n r y, |via e h n r y| ≤ 2*|y|+B
  loc : ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ r y, |y| ≤ M → |via e h n r y - p.d r y| < ε
  row : ∀ x ∉ range p.x, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ r, |p.gap r x (via e S n r x)| < ε

theorem table_uniform {e : Data} {S h : Tables} {B : ℝ} (ha : p.ApproxTables e S h B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, p.mse (via e S n r) (via e h n r) (p.T r) (p.d r) < ε := by
  by_contra hn
  obtain ⟨k,hk,hk'⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push_neg at hk'
  choose r hr using hk'
  obtain ⟨s,_,φ,hφ,ht⟩ := isCompact_univ.tendsto_subseq (x := r) (fun _ => mem_univ _)
  let i := k ∘ φ
  let t := r ∘ φ
  have hi : Tendsto i atTop atTop := (hk.comp hφ).tendsto_atTop
  let U := fun n => via e S (i n) (t n)
  let d := fun n => via e h (i n) (t n)
  have hd : p.localApprox d t := by
    intro M δ hδ
    filter_upwards [hi.eventually (ha.loc M δ hδ)] with n hn'
    exact hn' (t n)
  have hg : ∀ x ∉ range p.x, Tendsto (fun n => p.gap (t n) x (U n x)) atTop (𝓝 0) := by
    intro x hx
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hi.eventually (ha.row x hx δ hδ)] with n hn'
    rw [Real.dist_eq,sub_zero]
    exact hn' (t n)
  have hu (n) : Admissible p.source (U n) (d n) := ha.adm _ _
  have hs (n x) : |U n x| ≤ 2*|x|+B := ha.sig _ _ _
  have hm := p.mse_limit (h := d) ha.pos hs (fun n y => ha.recv _ _ _)
    (fun n => (hu n).sig) (fun n => (hu n).recv)
    (p.signal_limit_ae ht hs hg p.source) (p.receiver_limit ht hd)
  have hl := (hm.add (p.decoded_mse ht)).const_mul 2
  rw [zero_add,mul_zero] at hl
  obtain ⟨n,hn'⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  exact not_lt_of_ge ((hr (φ n)).trans
    (p.mse_via (hu n) (p.decoded (t n)).1 (p.decoded s).1)) hn'

theorem table_cover {e : Data} (hf : e.F = p.F) {S h : Tables} {B : ℝ}
    (ha : p.ApproxTables e S h B) (b : ℕ) :
    ∃ q ≥ b, (retained e q).Finite ∧
      ∀ T d, Admissible p.source T d → p.cost T d = p.optimum →
        ∃ r ∈ retained e q, p.mse (S q r) (h q r) T d < ((1/2:ℝ)^b)^2 := by
  obtain ⟨q,hq,hu⟩ := ((eventually_ge_atTop b).and
    (p.table_uniform ha (show 0 < ((1/2:ℝ)^b)^2 by positivity))).exists
  refine ⟨q,hq,retained_finite _ _,?_⟩
  intro T d ht ho
  obtain ⟨r,he,hp⟩ := (p.tests_iff e hf ht).mp ho
  refine ⟨_,retained_trunc e (hp q),?_⟩
  rw [p.mse_same he]
  exact hu r
end Wits.Gaussian.Parameters

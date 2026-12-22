/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.RationalGrid

@[expose] public section
/- Uniform estimates over *every* extension of a square prefix. We use a
   separate mesh for a qualitative version of the proof of Lemma 4.3.
   No polynomial-time modulus is inferred from sequential compactness. -/
open MeasureTheory Filter Set Topology
noncomputable section
namespace Wits.Grid
open Search
set_option maxHeartbeats 900000
def bits (n : ℕ) : ℕ := 2*n^2
def cut (n : ℕ) (r : Bits) := trunc (bits n) r

theorem bits_mono : StrictMono bits := by
  intro a b h
  unfold bits
  nlinarith

theorem cut_limit {k : ℕ → ℕ} {s : ℕ → Bits} {r : Bits}
    (hk : Tendsto k atTop atTop) (hs : Tendsto s atTop (𝓝 r)) :
    Tendsto (fun i => cut (k i) (s i)) atTop (𝓝 r) :=
  trunc_lim hs (bits_mono.tendsto_atTop.comp hk)

theorem uniform_lt {α : Type} [TopologicalSpace α] [FirstCountableTopology α]
    {D : Set α} (hD : IsCompact D) {u : ℕ → α → ℝ}
    (hu : ∀ (k : ℕ → ℕ) (x : ℕ → α) (a : α), Tendsto k atTop atTop →
        (∀ i, x i ∈ D) → a ∈ D → Tendsto x atTop (𝓝 a) →
        Tendsto (fun i => u (k i) (x i)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, ∀ a ∈ D, u n a < ε := by
  by_contra h
  obtain ⟨k,hk,hw⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  push_neg at hw
  choose x hx hx' using hw
  obtain ⟨a,ha,φ,hφ,ht⟩ := hD.tendsto_subseq hx
  have he' := hu (k ∘ φ) (x ∘ φ) a (hk.comp hφ).tendsto_atTop (fun _ => hx _) ha ht
  obtain ⟨n,hn⟩ := (he'.eventually (gt_mem_nhds he)).exists
  exact not_lt_of_ge (hx' (φ n)) hn

theorem round_cont {α : Type} [TopologicalSpace α] {f : α → ℝ → ℝ}
    (hc : Continuous (Function.uncurry f)) {r : ℕ → α} {a : α}
    (hr : Tendsto r atTop (𝓝 a)) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {x : ℕ → ℝ} {b : ℝ} (hx : Tendsto x atTop (𝓝 b)) :
    Tendsto (fun i => sample (k i) (f (r i)) (x i)) atTop (𝓝 (f a b)) := by
  have h : Tendsto (fun i => f (r i) (down (k i) (x i))) atTop (𝓝 (f a b)) :=
    (hc.tendsto (a,b)).comp (hr.prodMk_nhds (down_limit hk hx))
  apply (down_limit hk h).congr'
  have hm : Tendsto (fun i => (k i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  filter_upwards [hx.abs.eventually_lt_const (show |b| < |b|+1 by linarith),
    hm.eventually (eventually_ge_atTop (|b|+1))] with i h₁ h₂
  exact (sample_at (le_trans h₁.le h₂) _).symm

theorem uniform_sample {f : Bits → ℝ → ℝ}
    (hc : Continuous (Function.uncurry f)) (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r x, |x| ≤ M → |sample n (f (cut n r)) x - f r x| < ε := by
  let u (n : ℕ) (z : Bits × ℝ) := |sample n (f (cut n z.1)) z.2 - f z.1 z.2|
  have h : ∀ᶠ n in atTop, ∀ z ∈ (univ : Set Bits) ×ˢ (Icc (-M) M), u n z < ε := by
    refine uniform_lt (isCompact_univ.prod isCompact_Icc) ?_ he
    intro k z a hk _ _ ht
    have h1 := round_cont hc (cut_limit hk ht.fst_nhds) hk ht.snd_nhds
    have h2 := (hc.tendsto a).comp ht
    have h3 := (h1.sub h2).abs
    simpa only [u,Function.uncurry,Function.comp_apply,sub_self,abs_zero] using h3
  filter_upwards [h] with n hn
  exact fun r x hx => hn (r,x) ⟨mem_univ _,abs_le.mp hx⟩

end Wits.Grid
namespace Wits.Gaussian.Parameters
open Grid Search
set_option maxHeartbeats 1200000
variable (p : Parameters)

def conditional (r : Bits) (x v : ℝ) := row (p.k^2) (R (p.d r)) x v

theorem moving_row {s : ℕ → Bits} {r : Bits} (ht : Tendsto s atTop (𝓝 r))
    {x v : ℕ → ℝ} {a b : ℝ} (hx : Tendsto x atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun i => p.conditional (s i) (x i) (v i)) atTop (𝓝 (p.conditional r a b)) := by
  have h := (p.risk_joint.tendsto (profile r,b)).comp
    ((profile_cont.tendsto r |>.comp ht).prodMk_nhds hv)
  exact (((hv.sub hx).pow 2).const_mul (p.k^2)).add h

theorem moving_opt {s : ℕ → Bits} {r : Bits} (ht : Tendsto s atTop (𝓝 r))
    {x v : ℕ → ℝ} {a b : ℝ} (hx : Tendsto x atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (ho : ∀ i, p.gap (s i) (x i) (v i) ≤ e i) : Opt (p.k^2) (R (p.d r)) a b := by
  intro w
  have h := (p.moving_row ht hx (tendsto_const_nhds (x := w))).add he
  rw [add_zero] at h
  refine le_of_tendsto_of_tendsto (p.moving_row ht hx hv) h (.of_forall fun i => ?_)
  change row _ _ _ _ ≤ row _ _ _ _ + e i
  have hh : row (p.k^2) (R (p.d (s i))) (x i) (v i) -
      row (p.k^2) (R (p.d (s i))) (x i) (p.T (s i) (x i)) ≤ e i := ho i
  exact (sub_le_iff_le_add'.mp hh).trans (add_le_add ((p.signal_last _ _).1 w) le_rfl)

def rowDelta (n : ℕ) (r : Bits) (x v : ℝ) :=
  p.conditional (cut n r) (down n x) v - p.conditional r x v

theorem uniform_rows (M B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r x v, |x| ≤ M → |v| ≤ B →
      |p.rowDelta n r x v| < ε ∧
      |p.conditional r x (down n v) - p.conditional (cut n r) (down n x) v| < ε := by
  let u (n : ℕ) (z : Bits × ℝ × ℝ) :=
    max |p.rowDelta n z.1 z.2.1 z.2.2|
      |p.conditional z.1 z.2.1 (down n z.2.2) -
        p.conditional (cut n z.1) (down n z.2.1) z.2.2|
  have h : ∀ᶠ n in atTop, ∀ z ∈ (univ : Set Bits) ×ˢ Icc (-M) M ×ˢ Icc (-B) B, u n z < ε := by
    refine uniform_lt (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)) ?_ he
    intro k z a hk _ _ ht
    have h₁ := p.moving_row (cut_limit hk ht.fst_nhds) (down_limit hk ht.snd_nhds.fst_nhds) ht.snd_nhds.snd_nhds
    have h₂ := p.moving_row ht.fst_nhds ht.snd_nhds.fst_nhds ht.snd_nhds.snd_nhds
    have h₃ := p.moving_row ht.fst_nhds ht.snd_nhds.fst_nhds (down_limit hk ht.snd_nhds.snd_nhds)
    have h₄ := (h₁.sub h₂).abs.max (h₃.sub h₁).abs
    simpa only [u,rowDelta,sub_self,abs_zero,max_self] using h₄
  filter_upwards [h] with n hn
  exact fun r x v hx hv => max_lt_iff.mp (hn (r,x,v) ⟨mem_univ _,abs_le.mp hx,abs_le.mp hv⟩)

theorem uniform_grid_gap (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r x, |x| ≤ M → |p.gap r x (sample n (p.T (cut n r)) x)| < ε := by
  filter_upwards [p.uniform_rows M (2*(M+1)+p.D) (half_pos he),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop M)] with n hn hc
  intro r x hx
  rw [sample_at (show |x| ≤ n from hx.trans hc),abs_of_nonneg (p.gap_nonneg _ _ _)]
  let v := p.T (cut n r) (down n x)
  let w := p.T r x
  have hv : |v| ≤ 2*(M+1)+p.D :=
    (p.decoded_bound _ _).trans (by linarith [round_bd n x])
  have hw : |w| ≤ 2*(M+1)+p.D := (p.decoded_bound _ _).trans (by linarith)
  have h₁ := (abs_lt.mp (hn r x v hx hv).2).2
  have h₂ := (abs_lt.mp (hn r x w hx hw).1).2
  have h₃ : p.conditional (cut n r) (down n x) v ≤ p.conditional (cut n r) (down n x) w :=
    (p.signal_last _ _).1 _
  change p.conditional r x (down n v) - p.conditional r x w < ε
  unfold rowDelta at h₂
  linarith
end Wits.Gaussian.Parameters

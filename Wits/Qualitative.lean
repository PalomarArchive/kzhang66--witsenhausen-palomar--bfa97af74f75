/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.TableCover

@[expose] public section
/- Fixed alphabet size and fixed gain. The gap here is strictly
   positive but nonquantitative. It does not give the paper's rates. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.Parameters
open Search
set_option maxHeartbeats 1100000
variable (p : Parameters)

theorem closed_gap (C : (ℝ → ℝ) → Prop)
    (hclosed : ∀ (S : ℕ → ℝ → ℝ) (r : Bits),
      (∀ n, C (S n)) →
      (∀ᵐ x ∂p.source, Tendsto (fun n => S n x) atTop (𝓝 (p.T r x))) → C (p.T r))
    (havoid : ∀ r, p.cost (p.T r) (p.d r) = p.optimum → ¬ C (p.T r)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S h, Admissible p.source S h → C S → p.optimum + δ ≤ p.cost S h := by
  by_contra! hd
  choose S h ha hs he using fun n => hd (η n) (eta_pos n)
  have hc : Tendsto (fun n => p.cost (S n) (h n)) atTop (𝓝 p.optimum) := by
    have hu := eta_lim.const_add p.optimum
    rw [add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => cost_lower p.Kpos (ha n)) (fun n => (he n).le)
  obtain ⟨k,r,_,_,ho,_,ht,_⟩ := p.lemma_2_1_actions ha hc
  exact havoid r ho (hclosed (S ∘ k) r (fun n => hs _) ht)

def levels (N : ℕ) (S : ℝ → ℝ) := ∃ A : Finset ℝ, A.card ≤ N ∧ ∀ x, S x ∈ A

theorem finite_gap (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S h, Admissible p.source S h → levels N S →
      p.optimum + δ ≤ p.cost S h := by
  have himp (S : ℕ → ℝ → ℝ) (r : Bits)
      (hs : ∀ n, levels N (S n))
      (ht : ∀ᵐ x ∂p.source, Tendsto (fun n => S n x) atTop (𝓝 (p.T r x))) : False := by
    let E := {x | Tendsto (fun n => S n x) atTop (𝓝 (p.T r x))}
    have hi : E.Infinite := by
      intro hh
      have hn := hh.countable.measure_zero p.source
      have he : E =ᵐ[p.source] univ := by
        filter_upwards [ht] with x hx
        exact ⟨fun _ => mem_univ x,fun _ => hx⟩
      rw [measure_congr he,measure_univ] at hn
      exact one_ne_zero hn
    let g := Set.Infinite.natEmbedding E hi
    let x := fun i : Fin (N+1) => (g i.val).val
    have hx (i) : Tendsto (fun n => S n (x i)) atTop (𝓝 (p.T r (x i))) := (g i.val).property
    have hall : ∀ᶠ n in atTop, ∀ i j : Fin (N+1), i ≠ j → S n (x i) ≠ S n (x j) := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases h : i = j
      · exact .of_forall fun _ h' => (h' h).elim
      have hz : p.T r (x i) - p.T r (x j) ≠ 0 := sub_ne_zero.mpr (fun h' =>
        h (Fin.ext (g.injective (Subtype.ext ((p.strict_decoded r).injective h')))))
      filter_upwards [((hx i).sub (hx j)).eventually_ne hz] with n hn
      exact fun _ => sub_ne_zero.mp hn
    obtain ⟨n,hn⟩ := hall.exists
    obtain ⟨A,hA,hm⟩ := hs n
    let f : Fin (N+1) → A := fun i => ⟨S n (x i),hm _⟩
    have hfi : Function.Injective f := fun i j hij => by
      exact Classical.byContradiction (fun hij' => hn i j hij' (congrArg Subtype.val hij))
    have hb := Fintype.card_le_of_injective f hfi
    rw [Fintype.card_fin,Fintype.card_coe] at hb
    omega
  exact p.closed_gap (levels N) (fun S r hs ht => (himp S r hs ht).elim)
    (fun r _ hr => himp (fun _ => p.T r) r (fun _ => hr) (.of_forall fun _ => tendsto_const_nhds))

def JN (N : ℕ) := sInf {c | ∃ S h, Admissible p.source S h ∧ levels N S ∧ p.cost S h = c}

theorem JN_strict {N : ℕ} (hN : 1 ≤ N) : p.optimum < p.JN N := by
  obtain ⟨δ,hδ,hd⟩ := p.finite_gap N
  apply lt_of_lt_of_le (lt_add_of_pos_right p.optimum hδ)
  apply le_csInf
  · exact ⟨_,_,_,p.zero_policy.1,⟨{0},by simpa using hN,by simp⟩,rfl⟩
  rintro _ ⟨S,h,ha,hl,rfl⟩
  exact hd _ _ ha hl

theorem freq_right {P : ℝ → Prop} (he : ∀ᵐ x ∂p.source, P x) (x : ℝ) :
    ∃ᶠ y in 𝓝[>] x, P y := by
  intro hb
  obtain ⟨y,hy,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  have hz := gaussianReal_absolutelyContinuous' 0 p.Vpos (measure_mono_null hs (ae_iff.mp he))
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz
  exact not_le_of_gt (sub_pos.mpr (show x < y from hy)) hz

def gain (L : ℝ) (S : ℝ → ℝ) := ∀ x y, |(S x-x)-(S y-y)| ≤ L*|x-y|

theorem gain_closed (L : ℝ) (S : ℕ → ℝ → ℝ) (r : Bits) (hs : ∀ n, gain L (S n))
    (ht : ∀ᵐ x ∂p.source, Tendsto (fun n => S n x) atTop (𝓝 (p.T r x))) :
    gain L (p.T r) := by
  let f := fun x => p.T r x-x
  have hr (x : ℝ) : Tendsto f (𝓝[>] x) (𝓝 (f x)) :=
    (right_continuous p.Kpos (p.decoded_smooth r).1.continuous (p.signal_last r) x).sub
      nhdsWithin_le_nhds
  have h1 : ∀ᵐ x ∂p.source, ∀ᵐ y ∂p.source, |f x-f y| ≤ L*|x-y| := by
    filter_upwards [ht] with x hx
    filter_upwards [ht] with y hy
    exact le_of_tendsto (((hx.sub_const x).sub (hy.sub_const y)).abs)
      (.of_forall (fun n => hs n x y))
  have h2 : ∀ᵐ x ∂p.source, ∀ y, |f x-f y| ≤ L*|x-y| := by
    filter_upwards [h1] with x hx
    intro y
    have hy : Tendsto id (𝓝[>] y) (𝓝 y) := nhdsWithin_le_nhds
    apply sub_nonpos.mp
    refine le_of_tendsto_of_frequently (((hr y).const_sub (f x)).abs.sub
      ((hy.const_sub x).abs.const_mul L)) ?_
    exact (p.freq_right hx y).mono (fun z hz => sub_nonpos.mpr hz)
  intro x y
  have hx : Tendsto id (𝓝[>] x) (𝓝 x) := nhdsWithin_le_nhds
  apply sub_nonpos.mp
  refine le_of_tendsto_of_frequently (((hr x).sub_const (f y)).abs.sub
    ((hx.sub_const y).abs.const_mul L)) ?_
  exact (p.freq_right h2 x).mono (fun z hz => sub_nonpos.mpr (hz y))

theorem fixed_gain_gap (L : ℝ)
    (hjump : ∀ r, p.cost (p.T r) (p.d r) = p.optimum → ∃ x, ¬ ContinuousAt (p.T r) x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S h, Admissible p.source S h → gain L S →
      p.optimum + δ ≤ p.cost S h := by
  apply p.closed_gap (gain L) (p.gain_closed L)
  intro r ho hg
  obtain ⟨x,hx⟩ := hjump r ho
  apply hx
  have hl : LipschitzWith (Real.toNNReal L) (fun y => p.T r y-y) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [Real.dist_eq]
    exact (hg a b).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))
  simpa [Pi.add_def] using (hl.continuous.continuousAt (x := x)).add (continuousAt_id' x)
end Wits.Gaussian.Parameters

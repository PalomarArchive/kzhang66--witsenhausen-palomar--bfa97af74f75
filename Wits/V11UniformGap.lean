/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V11BoxLimit
public import Wits.V11BandTransfer

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

variable {d : ℕ} {α : ℝ}

theorem box_avoid {V D : ℕ → ℝ → ℝ} {u : ℕ → Coefs d}
    (hp : band p) (hα : 0 < α)
    (ha : ∀ n, Admissible p.source (V n) (D n))
    (hc : Tendsto (fun n => p.cost (V n) (D n)) atTop (𝓝 p.optimum))
    (hu : ∀ n, u n ∈ Metric.sphere (0 : Coefs d) 1)
    (hv : ∀ n, α ≤ p.source.real {x | boxEval (u n) x (V n x) = 0}) : False := by
  obtain ⟨j,r,hj,hr,ho,hd,hx,_⟩ := p.lemma_2_1_actions ha hc
  have ht : p.T r ∈ p.canonical := by
    have he : p.fit (p.T r) = p.d r := hd.symm
    unfold canonical
    simp only [mem_setOf,he]
    exact ⟨hr,ho,right_continuous p.Kpos (p.decoded_smooth r).1.continuous (p.signal_last r)⟩
  obtain ⟨C,hC,i,hi,hl⟩ := (isCompact_sphere (0 : Coefs d) 1).tendsto_subseq
    (x := u ∘ j) (fun n => hu (j n))
  have hne : C ≠ 0 := by
    rintro rfl
    simp at hC
  have hm := box_vanish (V := fun n => V (j (i n))) ht hp hne hl
    (fun n => (ha _).sig) (hx.mono fun _ hh => hh.comp hi.tendsto_atTop)
  exact (not_le.mpr hα) (ge_of_tendsto hm (Eventually.of_forall (fun n => hv (j (i n)))))

theorem band_avoid {q : ℕ → Parameters} {ε : ℕ → ℝ} {V D : ℕ → ℝ → ℝ} {P : ℕ → BiPoly}
    (hα : 0 < α) (hq : ∀ n, band (q n)) (hε : Tendsto ε atTop (𝓝 0))
    (ha : ∀ n, Admissible (q n).source (V n) (D n))
    (hc : ∀ n, (q n).cost (V n) (D n) < (q n).optimum + ε n)
    (hne : ∀ n, P n ≠ 0) (hd : ∀ n, boundedDegrees d (P n))
    (hv : ∀ n, α ≤ (q n).source.real {x | evaluate (P n) x (V n x) = 0}) : False := by
  obtain ⟨k,hk,j,hj,hl⟩ := (isCompact_Icc (a := (0.1:ℝ)) (b := 0.5)).tendsto_subseq
    (x := fun n => (q n).k) (fun n => (hq n).2)
  let p : Parameters := ⟨k,5,lt_of_lt_of_le (by norm_num) hk.1,by norm_num,fun _ => 0⟩
  have hp : band p := ⟨rfl,hk⟩
  have ht := band_limit (V := V ∘ j) (D := D ∘ j) (q := q ∘ j)
    hp (fun n => hq _) hl (hε.comp hj.tendsto_atTop) (fun n => ha _) (fun n => hc _)
  apply box_avoid (u := fun n => unitBox (box d (P (j n)))) hp hα _ ht
    (fun n => unit_mem (box_ne_zero (hd _) (hne _)))
  · intro n
    have hm := hv (j n)
    rw [same_source hp (hq _)] at hm
    apply hm.trans
    refine measureReal_mono ?_
    intro x hx
    simp only [mem_setOf,eval_box (hd _)] at hx
    simp only [mem_setOf,Function.comp_apply,unit_eval,hx,mul_zero]
  · intro n
    rw [← same_source hp (hq (j n))]
    exact ha _

theorem theorem_S19_1_uniform (d : ℕ) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Parameters, band q → ∀ S h, Admissible q.source S h →
      ∀ P : BiPoly, P ≠ 0 → boundedDegrees d P →
      α ≤ q.source.real {x | evaluate P x (S x) = 0} →
      q.optimum + δ ≤ q.cost S h := by
  by_contra! hn
  obtain ⟨ε,_,he,hl⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose q hq V D ha P hne hd hv hc using fun n => hn (ε n) (he n)
  exact band_avoid hα hq hl ha hc hne hd hv

end Wits.Gaussian.V11

/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.FineSupply

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Fine
open Parameters Search Central Dual
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h : ℝ → ℝ} {r s : Bits} {x u v a b m z : ℝ} {N : ℕ}
variable {α t B : ℝ} {K : Set ℝ}
variable {C d f W e : ℝ} {I J : Set ℝ} {M : ℕ}

open Resolution
def bands (N M : ℕ) := Finset.range M ∪ Finset.Ico (N-M) N
theorem bands_count (N M : ℕ) : (bands N M).card ≤ 2*M := by
  apply (Finset.card_union_le _ _).trans
  rw [Finset.card_range,Nat.card_Ico]
  omega

theorem low_high (hn : 0 < N) {q : ℝ} (hm : (N:ℝ)*q < M)
    (hx : Resolution.F x ≤ q ∨ 1-q ≤ Resolution.F x) :
    Resolution.rank N x ∈ bands N M := by
  have hp := (F_range x).1
  rcases hx with h|h
  · apply Finset.mem_union_left
    rw [Finset.mem_range,Resolution.rank,Nat.floor_lt (by positivity)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) hm
  apply Finset.mem_union_right
  refine Finset.mem_Ico.mpr ⟨?_,rank_lt hn _⟩
  have h' : (N:ℝ) < (Resolution.rank N x:ℝ)+M+1 := by
    unfold Resolution.rank
    linarith only [hm,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N),
      Nat.lt_floor_add_one ((N:ℝ)*Resolution.F x)]
  have hh : N < Resolution.rank N x+M+1 := by exact_mod_cast h'
  omega

theorem outside_counts (p : Parameters) (T : ℝ → ℝ) {q : ℝ}
    (hq : 0 < q) (hq' : q < 1/2) :
    ∃ a b : ℝ, a ≤ b ∧ ∀ N : ℕ, 0 < N → ∀ M : ℕ, (N:ℝ)*q < M →
      ∃ A : Finset ℝ, A.card ≤ 2*M ∧ ∀ x ∈ (Ioc a b)ᶜ, free p N T x ∈ A := by
  obtain ⟨l,hl⟩ := F_surj hq (by linarith)
  obtain ⟨u,hu⟩ := F_surj (show 0 < 1-q by linarith) (by linarith)
  let c := p.σ*Resolution.s
  have hp : 0 < c := mul_pos p.hs Resolution.sp
  have hle : l ≤ u := F_strict.le_iff_le.mp (by rw [hl,hu];linarith)
  refine ⟨c*l,c*u,mul_le_mul_of_nonneg_left hle hp.le,?_⟩
  intro N hn M hm
  let g := fun i => T (p.σ*(Resolution.s*anchor N i))
  refine ⟨(bands N M).image g,Finset.card_image_le.trans (bands_count N M),?_⟩
  intro x hx
  let y := x/c
  have he : c*y = x := mul_div_cancel₀ _ hp.ne'
  have hy : Resolution.F y ≤ q ∨ 1-q ≤ Resolution.F y := by
    by_cases h : x ≤ c*l
    · left
      rw [← hl,F_strict.le_iff_le]
      exact le_of_mul_le_mul_left (he.le.trans h) hp
    have h' : c*u < x := lt_of_not_ge (fun hh => hx ⟨lt_of_not_ge h,hh⟩)
    right
    rw [← hu,F_strict.le_iff_le]
    exact le_of_mul_le_mul_left (h'.le.trans he.ge) hp
  apply Finset.mem_image.mpr
  refine ⟨_,low_high hn hm hy,?_⟩
  have hr := free_read p T (in_cell.mpr (rfl : Resolution.rank N y = Resolution.rank N y))
  rw [← mul_assoc,show p.σ*Resolution.s*y = x from he] at hr
  exact hr.symm

theorem tail_code (ht : T ∈ p.canonical) (hn : 0 < N)
    (h : ∃ A : Finset ℝ, A.card ≤ M ∧ ∀ x ∈ I, free p N T x ∈ A) :
    Code p T I M (96*p.k^2*p.σ^2/(N:ℝ)^2) := by
  have hm := (free_admissible ht hn).sig
  have hf : (range (free p N T)).Finite := by
    obtain ⟨A,_,ha⟩ := free_levels p T hn
    exact A.finite_toSet.subset (range_subset_iff.mpr ha)
  refine ⟨_,hm,hf,h,?_⟩
  apply le_trans (setIntegral_le_integral (charge_integrable ht hm hf)
    (.of_forall fun _ => Gain.charge_nn ht _ _))
  rw [Gain.charge_cost ht (free_admissible ht hn)]
  exact (free_cost ht hn).le

end Wits.Gaussian.Fine

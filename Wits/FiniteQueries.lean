/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.PointInformation

@[expose] public section
/- v8 L535, impossibility for arbitrary precision inputs at jumps.
   A computation that ends has a finite transcript, possibly adaptive.
   Only the transcript property is used, without assuming an implementation. -/
open Set Filter Topology
noncomputable section
namespace Wits.Oracle
set_option maxHeartbeats 650000
abbrev Answers := ℕ → ℚ
def Valid (x : ℝ) (u : Answers) := ∀ n, |(u n:ℝ)-x| ≤ (1/2:ℝ)^n
def Strict (x : ℝ) (u : Answers) := ∀ n, |(u n:ℝ)-x| < (1/2:ℝ)^n
def Finite (e : Answers → ℚ) :=
  ∀ x u, Valid x u → ∃ s : Finset ℕ, ∀ y v, Valid y v → (∀ i ∈ s, v i = u i) → e v = e u
def Accurate (f : ℝ → ℝ) (ε : ℝ) (e : Answers → ℚ) :=
  ∀ x u, Valid x u → |f x - e u| ≤ ε

theorem slack (x : ℝ) : ∃ u, Strict x u := by
  have h (i : ℕ) : ∃ t : ℚ, |(t:ℝ)-x| < (1/2:ℝ)^i := by
    obtain ⟨t,hl,hu⟩ := exists_rat_btwn (show x < x+(1/2:ℝ)^i by
      exact lt_add_of_pos_right x (by positivity))
    exact ⟨t,by rw [abs_of_pos (sub_pos.mpr hl)]; linarith⟩
  choose u hu using h
  exact ⟨u,hu⟩

theorem compatible {x : ℝ} {u : Answers} (h : Strict x u) (s : Finset ℕ) :
    ∀ᶠ y in 𝓝 x, ∃ v, Valid y v ∧ ∀ i ∈ s, v i = u i := by
  have h1 (i : ℕ) : ∀ᶠ y in 𝓝 x, |(u i:ℝ)-y| < (1/2:ℝ)^i :=
    ((continuous_const.sub continuous_id).abs.tendsto x).eventually (gt_mem_nhds (h i))
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr (fun i _ => h1 i)] with y hy
  obtain ⟨w,hw⟩ := slack y
  refine ⟨fun i => if i ∈ s then u i else w i,?_,fun i hi => if_pos hi⟩
  intro i
  by_cases hi : i ∈ s
  · simpa only [if_pos hi] using (hy i hi).le
  simpa only [if_neg hi] using (hw i).le

theorem neighborhood {f : ℝ → ℝ} {ε : ℝ} {e : Answers → ℚ}
    (he : Finite e) (ha : Accurate f ε e) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, |f x-f y| ≤ 2*ε := by
  obtain ⟨u,hu⟩ := slack x
  have h : Valid x u := fun i => (hu i).le
  obtain ⟨s,hs⟩ := he x u h
  filter_upwards [compatible hu s] with y hy
  obtain ⟨v,hv,heq⟩ := hy
  have h1 := ha y v hv
  rw [hs y v hv heq,abs_sub_comm] at h1
  exact (abs_sub_le _ (e u:ℝ) _).trans (by linarith [ha x u h])

theorem jump {f : ℝ → ℝ} {ε x l : ℝ} (hl : Tendsto f (𝓝[<] x) (𝓝 l))
    (h : 2*ε < |f x-l|) : ¬∃ e, Finite e ∧ Accurate f ε e := by
  rintro ⟨e,he,ha⟩
  have hh := (tendsto_const_nhds (x := f x) |>.sub hl).abs
  exact not_le_of_gt h (le_of_tendsto hh ((neighborhood he ha x).filter_mono nhdsWithin_le_nhds))

theorem action_at_jump {T : ℝ → ℝ} (hm : Monotone T) {x ε : ℝ}
    (h : 2*ε < T x - sSup (T '' Iio x)) :
    ¬∃ e, Finite e ∧ Accurate (fun t => T t - t) ε e := by
  have ht : Tendsto (fun t => T t - t) (𝓝[<] x) (𝓝 (sSup (T '' Iio x)-x)) :=
    (hm.tendsto_nhdsLT x).sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  apply jump ht
  rw [sub_sub_sub_cancel_right]
  exact h.trans_le (le_abs_self _)
end Wits.Oracle

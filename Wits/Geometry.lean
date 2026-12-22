/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Base

@[expose] public section
/- Section 2 and the right-limit argument in Section 4. R is the risk as a real function of the signal.
   No probabilistic assertions about a fitted receiver are presumed in its definition. -/
open Set Filter Topology
noncomputable section
namespace Wits
def row (K : ℝ) (R : ℝ → ℝ) (x v : ℝ) := K*(v-x)^2 + R v
def Opt (K : ℝ) (R : ℝ → ℝ) (x v : ℝ) : Prop := ∀ w, row K R x v ≤ row K R x w
def Last (K : ℝ) (R : ℝ → ℝ) (x v : ℝ) : Prop :=
  Opt K R x v ∧ ∀ w, Opt K R x w → w ≤ v

variable {K : ℝ} {R T : ℝ → ℝ} {x y a b v w t : ℝ}

theorem growth {D : ℝ} (hk : 0 < K) (hR : 0 ≤ R v)
    (hD : 0 ≤ D) (h : row K R x v ≤ K * (x^2 + D^2)) : |v| ≤ 2*|x| + D := by
  have h1 : (v-x)^2 ≤ x^2 + D^2 := by
    apply le_of_mul_le_mul_left _ hk
    unfold row at h
    linarith
  have h2 : |v-x| ≤ |x|+D := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith [mul_nonneg (abs_nonneg x) hD, sq_abs x]
  have h3 := abs_add_le (v-x) x
  rw [sub_add_cancel] at h3
  linarith

theorem last_exists (hk : 0 < K) (hr : Continuous R) (hn : ∀ u, 0 ≤ R u) (x : ℝ) :
    ∃ v, Last K R x v := by
  let D := Real.sqrt (R 0 / K)
  let B := 2*|x| + D
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hB : 0 ≤ B := by unfold B; positivity
  have h0 : row K R x 0 = K * (x^2 + D^2) := by
    unfold row D
    rw [Real.sq_sqrt (div_nonneg (hn 0) hk.le)]
    field_simp
    ring
  have hmem : ∀ u, row K R x u ≤ row K R x 0 → u ∈ Icc (-B) B := by
    intro u hu
    rw [h0] at hu
    exact abs_le.mp (growth hk (hn u) hD hu)
  have hc : Continuous (row K R x) := by unfold row; fun_prop
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-B) B).Nonempty from ⟨0, hmem 0 le_rfl⟩) hc.continuousOn
  have hu0 := hu (hmem 0 le_rfl)
  have hm : Opt K R x u := by
    intro z
    rcases le_total (row K R x z) (row K R x 0) with h|h
    · exact hu (hmem z h)
    · exact le_trans hu0 h
  let A := {z | row K R x z ≤ row K R x u}
  have ha : IsCompact A := isCompact_Icc.of_isClosed_subset (isClosed_le hc continuous_const)
    (show A ⊆ Icc (-B) B from fun z hz => hmem z (le_trans hz hu0))
  obtain ⟨z, hz, hz'⟩ := ha.exists_isMaxOn ⟨u, show row K R x u ≤ row K R x u from le_rfl⟩ continuous_id.continuousOn
  exact ⟨z, fun j => le_trans hz (hm j), fun j hj => hz' (hj u)⟩

theorem exchange (K : ℝ) (R : ℝ → ℝ) (x y v w : ℝ) :
    row K R x v - row K R x w + (row K R y w - row K R y v)
    = 2*K*(y-x)*(v-w) := by unfold row; ring

theorem ordered (hk : 0 < K) (hxy : x < y) (hx : Opt K R x v) (hy : Opt K R y w) :
    v ≤ w := by
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ (show 0 < 2*K*(y-x) by exact mul_pos (by positivity) (sub_pos.mpr hxy))
  rw [← exchange K R x y v w]
  linarith [hx w, hy v]

theorem mono_choice (hk : 0 < K) (hT : ∀ x, Opt K R x (T x)) : Monotone T := by
  intro x y hxy
  rcases hxy.eq_or_lt with e|l
  · rw [e]
  exact ordered hk l (hT x) (hT y)

theorem ties_countable (hk : 0 < K) (R : ℝ → ℝ) :
    {x | ∃ a b, Opt K R x a ∧ Opt K R x b ∧ a < b}.Countable := by
  let U := fun x => {v | ∃ a b, Opt K R x a ∧ Opt K R x b ∧ v ∈ Ioo a b}
  apply Set.PairwiseDisjoint.countable_of_nonempty_interior (s := U)
  · intro x _ y _ hne
    apply Set.disjoint_left.mpr
    rintro v ⟨a,b,ha,hb,hv,hv'⟩ ⟨c,d,hc,hd,hw,hw'⟩
    rcases lt_or_gt_of_ne hne with h|h
    · exact (not_lt_of_ge (ordered hk h hb hc)) (hw.trans hv')
    · exact (not_lt_of_ge (ordered hk h hd ha)) (hv.trans hw')
  · rintro x ⟨a,b,ha,hb,hab⟩
    obtain ⟨v,hv,hv'⟩ := exists_between hab
    exact ⟨v, mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Ioo_mem_nhds hv hv') fun z hz => ⟨a,b,ha,hb,hz⟩)⟩

theorem closed_choice {α : Type} {l : Filter α} [NeBot l] {X V : α → ℝ}
    (hR : Continuous R) (hx : Tendsto X l (𝓝 x)) (hv : Tendsto V l (𝓝 v))
    (hm : ∀ᶠ i in l, Opt K R (X i) (V i)) : Opt K R x v := by
  intro z
  have h : ∀ (W : α → ℝ) (w : ℝ), Tendsto W l (𝓝 w) →
      Tendsto (fun i => row K R (X i) (W i)) l (𝓝 (row K R x w)) := by
    intro W w hw
    exact (tendsto_const_nhds.mul ((hw.sub hx).pow 2)).add ((hR.tendsto w).comp hw)
  exact le_of_tendsto_of_tendsto (h V v hv) (h (fun _ => z) z tendsto_const_nhds)
    (hm.mono fun i hi => hi z)

theorem right_choice (hk : 0 < K) (hR : Continuous R) (hT : ∀ x, Opt K R x (T x)) (x : ℝ) :
    Last K R x (sInf (T '' Ioi x)) := by
  have hm := mono_choice hk hT
  refine ⟨closed_choice hR (tendsto_id.mono_left nhdsWithin_le_nhds) (hm.tendsto_nhdsGT x) (.of_forall hT), ?_⟩
  intro v hv
  apply le_csInf ((nonempty_Ioi).image T)
  rintro _ ⟨y,hy,rfl⟩
  exact ordered hk hy hv (hT y)

theorem right_continuous (hk : 0 < K) (hR : Continuous R) (hT : ∀ x, Last K R x (T x)) (x : ℝ) :
    Tendsto T (𝓝[>] x) (𝓝 (T x)) := by
  have hm := fun y => (hT y).1
  have hr := right_choice hk hR hm x
  have he := le_antisymm ((hT x).2 _ hr.1) (hr.2 _ (hm x))
  exact he ▸ (mono_choice hk hm).tendsto_nhdsGT x

theorem stationary (h : Opt K R x v) (d : HasDerivAt R a v) : K*(2*(v-x))+a = 0 := by
  have hm : IsLocalMin (row K R x) v := Filter.Eventually.of_forall h
  have p := (hasDerivAt_id' v).sub_const x
  unfold row at hm
  simp only [sq] at hm
  have hd := hm.hasDerivAt_eq_zero (((p.mul p).const_mul K).add d)
  norm_num at hd
  linarith

theorem strict_choice (hk : 0 < K) (hR : Differentiable ℝ R) (hT : ∀ x, Opt K R x (T x)) :
    StrictMono T := by
  intro x y hxy
  refine lt_of_le_of_ne (ordered hk hxy (hT x) (hT y)) ?_
  intro he
  have hx := hT x
  rw [he] at hx
  have hd := (hR (T y)).hasDerivAt
  nlinarith [stationary hx hd, stationary (hT y) hd, mul_pos hk (sub_pos.mpr hxy)]

theorem support_line (h : Opt K R x a) (v : ℝ) :
    K*a^2 + R a + 2*K*x*(v-a) ≤ K*v^2 + R v := by
  specialize h v
  unfold row at h
  linarith

theorem chord_gap (ha : Opt K R x a) (hb : Opt K R x b) (hv : v = (1-t)*a+t*b) :
    row K R x v - row K R x a =
    K*v^2+R v - ((1-t)*(K*a^2+R a)+t*(K*b^2+R b)) := by
  have he := le_antisymm (hb a) (ha b)
  unfold row at *
  rw [show R b = K*(a-x)^2+R a - K*(b-x)^2 by linarith, hv]
  ring

theorem shift_bound (hk : 0 < K) (ht : 0 < t) (hT : ∀ x, Opt K R x (T x)) (x v : ℝ) :
    |v - T x| ≤ T (x+t) - T (x-t) + (row K R x v - row K R x (T x))/(2*K*t) := by
  have hm := mono_choice hk hT
  have hp : 0 < 2*K*t := by positivity
  have h1 : v - T (x+t) ≤ (row K R x v - row K R x (T x))/(2*K*t) := by
    rw [le_div_iff₀ hp]
    linarith [exchange K R x (x+t) v (T (x+t)), hT (x+t) v, hT x (T (x+t))]
  have h2 : T (x-t) - v ≤ (row K R x v - row K R x (T x))/(2*K*t) := by
    rw [le_div_iff₀ hp]
    linarith [exchange K R (x-t) x (T (x-t)) v, hT (x-t) v, hT x (T (x-t))]
  exact abs_le.mpr ⟨by linarith [hm (show x ≤ x+t by linarith)], by linarith [hm (show x-t ≤ x by linarith)]⟩

end Wits

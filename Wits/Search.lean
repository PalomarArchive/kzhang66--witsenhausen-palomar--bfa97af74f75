/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Base

@[expose] public section
/- The selection rule on actual binary streams. q starts at 0 here (stage q+1).
   A prefix is always represented by the stream ending in zeros. -/
open Set Filter Topology
noncomputable section
namespace Wits.Search
abbrev Bits := ℕ → Bool
def rank (s : Bits) : ℕ → ℕ
| 0 => 0
| n+1 => 2 * rank s n + (s n).toNat
def trunc (n : ℕ) (s : Bits) : Bits := fun i => if i < n then s i else false
def Before (s t : Bits) := ∀ n, rank s n ≤ rank t n

variable {s t u : Bits} {n m : ℕ}

theorem rank_bound (s : Bits) (n : ℕ) : rank s n < 2^n := by
  induction n with
  | zero => simp [rank]
  | succ i hi =>
    rw [rank, pow_succ]
    cases s i <;> simp <;> omega

theorem rank_short (h : rank s n ≤ rank t n) (hm : m ≤ n) : rank s m ≤ rank t m := by
  induction n with
  | zero => simpa only [show m = 0 by omega] using h
  | succ i hi =>
    rcases Nat.eq_or_lt_of_le hm with he|hl
    · rwa [he]
    apply hi _ (by omega)
    rw [rank, rank] at h
    cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at h <;> omega

theorem rank_agree (h : rank s n = rank t n) : ∀ i < n, s i = t i := by
  intro i hi
  have h1 := rank_short h.le (show i+1 ≤ n by omega)
  have h2 := rank_short h.ge (show i+1 ≤ n by omega)
  rw [rank,rank] at h1 h2
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at * <;> omega

theorem agree_rank (h : ∀ i < n, s i = t i) : rank s n = rank t n := by
  induction n with
  | zero => rfl
  | succ i hi =>
    rw [rank,rank,h i (by omega),hi (fun j hj => h j (by omega))]

theorem rank_trunc (s : Bits) (n : ℕ) : rank (trunc n s) n = rank s n :=
  agree_rank fun i hi => by simp [trunc,hi]

theorem trunc_eq (h : rank s n = rank t n) : trunc n s = trunc n t := by
  funext i
  by_cases hi : i < n
  · simp [trunc,hi,rank_agree h i hi]
  simp [trunc,hi]

theorem trunc_twice (s : Bits) (hm : m ≤ n) : trunc n (trunc m s) = trunc m s := by
  funext i
  by_cases hi : i < n
  · simp [trunc,hi]
  simp [trunc,hi,show ¬i<m by omega]

theorem before_of_rank (hs : trunc n s = s) (h : rank s n ≤ rank t n) : Before s t := by
  intro m
  rcases le_total m n with hm|hm
  · exact rank_short h hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ i hni ih =>
    have hi : s i = false := by nth_rw 1 [← hs]; simp [trunc,not_lt.mpr hni]
    rw [rank,rank,hi]
    simp
    omega

theorem before_unique (h : Before s t) (g : Before t s) : s = t := by
  funext i
  exact rank_agree (le_antisymm (h (i+1)) (g (i+1))) i (by omega)

theorem eventual_trunc {α : Type} {l : Filter α} {f : α → Bits}
    (h : Tendsto f l (𝓝 s)) (n : ℕ) : ∀ᶠ i in l, trunc n (f i) = trunc n s := by
  have h' : ∀ᶠ i in l, ∀ j ∈ Iio n, f i j = s j := by
    rw [eventually_all_finite (finite_Iio n)]
    intro j _
    exact (tendsto_nhds.mp (tendsto_pi_nhds.mp h j) {s j} (isOpen_discrete _) (by simp))
  exact h'.mono fun i hi => trunc_eq (agree_rank hi)

theorem stable (f : ℕ → Bits) (h : ∀ i, Before (f i) (f (i+1))) :
    ∃ s, Tendsto f atTop (𝓝 s) ∧ ∀ n, ∀ᶠ i in atTop, rank (f i) n = rank s n := by
  obtain ⟨s,_,φ,hφ,hlim⟩ := isCompact_univ.tendsto_subseq (x := f) (fun _ => mem_univ _)
  have eq : ∀ n, ∀ᶠ i in atTop, rank (f i) n = rank s n := by
    intro n
    have hm : Monotone (fun i => rank (f i) n) := monotone_nat_of_le_succ fun i => h i n
    obtain ⟨N,hN⟩ := eventually_atTop.1 (eventual_trunc hlim n)
    have hn (i) (hi : N ≤ i) : rank (f (φ i)) n = rank s n := by
      rw [← rank_trunc (f (φ i)) n, show trunc n (f (φ i)) = _ from hN i hi,rank_trunc]
    refine eventually_atTop.2 ⟨φ N, fun i hi => le_antisymm ?_ ?_⟩
    · exact (hm (hφ.id_le i)).trans (hn i (le_trans (hφ.id_le N) hi)).le
    · exact (hn N le_rfl).ge.trans (hm hi)
  refine ⟨s,tendsto_pi_nhds.mpr fun j => tendsto_nhds_of_eventually_eq ?_,eq⟩
  exact (eq (j+1)).mono fun i hi => rank_agree hi j (by omega)

def η (q : ℕ) : ℝ := (1/2:ℝ)^(q+4)
theorem eta_pos (q : ℕ) : 0 < η q := by unfold η; positivity
theorem eta_lim : Tendsto η atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  unfold η
  simpa only [pow_add,zero_mul] using h.mul_const ((1/2:ℝ)^4)

/-- The error input is precisely the uniform score part of (4.6).
    Values of score off the finite prefix set have no effect. -/
structure Data where
  width : ℕ → ℕ
  inc : StrictMono width
  score : ℕ → Bits → ℝ
  F : Bits → ℝ
  err : ∀ q s, |score q (trunc (width q) s) - F s| ≤ η q / 2

namespace Data
variable (d : Data)

def scoreAt (q : ℕ) (s : Bits) := d.score q (trunc (d.width q) s)
theorem score_cont (q : ℕ) : Continuous (d.scoreAt q) := by
  refine continuous_iff_continuousAt.mpr fun s => tendsto_nhds_of_eventually_eq ?_
  exact (eventual_trunc (s := s) (f := id) tendsto_id (d.width q)).mono
    fun i hi => congrArg (d.score q) hi

theorem F_cont : Continuous d.F := by
  refine continuous_iff_continuousAt.mpr fun s => Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨q,hq⟩ := (eta_lim.eventually (gt_mem_nhds he)).exists
  filter_upwards [eventual_trunc (s := s) (f := id) tendsto_id (d.width q)] with t ht
  have h1 := abs_le.mp (d.err q s)
  have h2 := abs_le.mp (d.err q t)
  change trunc _ t = _ at ht
  rw [ht] at h2
  rw [Real.dist_eq,abs_lt]
  change η q < ε at hq
  constructor <;> linarith

theorem min_score (q : ℕ) : ∃ s, ∀ t, d.scoreAt q s ≤ d.scoreAt q t := by
  obtain ⟨s,_,hs⟩ := isCompact_univ.exists_isMinOn univ_nonempty (d.score_cont q).continuousOn
  exact ⟨s, fun t => hs (mem_univ t)⟩

theorem min_F : ∃ s, ∀ t, d.F s ≤ d.F t := by
  obtain ⟨s,_,hs⟩ := isCompact_univ.exists_isMinOn univ_nonempty d.F_cont.continuousOn
  exact ⟨s, fun t => hs (mem_univ t)⟩

def z (q : ℕ) := d.scoreAt q (d.min_score q).choose
def pass (q : ℕ) (s : Bits) := d.scoreAt q s ≤ d.z q + 3 * η q
def best (s : Bits) := ∀ t, d.F s ≤ d.F t

theorem lower (q : ℕ) (s : Bits) : d.z q - η q / 2 ≤ d.F s := by
  have hz : d.z q ≤ d.score q (trunc (d.width q) s) := (d.min_score q).choose_spec s
  linarith [(abs_le.mp (d.err q s)).2]

theorem upper (q : ℕ) (hs : d.best s) : d.F s ≤ d.z q + η q/2 := by
  let a := (d.min_score q).choose
  change d.F s ≤ d.score q (trunc (d.width q) a) + η q/2
  linarith [hs a, (abs_le.mp (d.err q a)).1]

theorem pass_best (q : ℕ) (hs : d.best s) : d.pass q s := by
  unfold pass scoreAt
  linarith [d.upper q hs, (abs_le.mp (d.err q s)).2, eta_pos q]

theorem passing (q : ℕ) (hs : d.pass q s) (t : Bits) : d.F s ≤ d.F t + 4 * η q := by
  unfold pass scoreAt at hs
  linarith [(abs_le.mp (d.err q s)).1,d.lower q t]

theorem all_tests (s : Bits) : (∀ q, d.pass q s) ↔ d.best s := by
  refine ⟨fun h t => ?_,fun h q => d.pass_best q h⟩
  have ht : Tendsto (fun q => d.F t + 4*η q) atTop (𝓝 (d.F t)) := by
    simpa using (eta_lim.const_mul 4).const_add (d.F t)
  exact ge_of_tendsto ht (.of_forall fun q => d.passing q (h q) t)

theorem enclosure (q : ℕ) (s : Bits) (ha : d.pass q s) (J : ℝ)
    (hhi : J ≤ d.scoreAt q s + η q/2) :
    (∀ t, d.z q - η q/2 ≤ d.F t) ∧ J ≤ d.z q + 7*η q/2 ∧
    d.z q + 7*η q/2 - (d.z q - η q/2) ≤ (1/2:ℝ)^(q+1) := by
  refine ⟨d.lower q, by unfold pass at ha; linarith, ?_⟩
  unfold η
  rw [pow_add, pow_succ _ q]
  linarith [show (0:ℝ) < (1/2:ℝ)^q by positivity]

def Ready (q : ℕ) (old : Bits) :=
  trunc (d.width q) old = old ∧ ∀ a, d.best a → Before old a

def Eligible (q : ℕ) (old s : Bits) :=
  trunc (d.width q) s = s ∧ d.pass q s ∧ Before old s

def Pick (q : ℕ) (old s : Bits) :=
  d.Eligible q old s ∧ ∀ u, d.Eligible q old u → Before s u

theorem eligible_best {q : ℕ} (hr : d.Ready q s) (hb : d.best t) :
    d.Eligible q s (trunc (d.width q) t) := by
  refine ⟨trunc_twice _ le_rfl, ?_, before_of_rank hr.1 ?_⟩
  · unfold pass scoreAt
    rw [trunc_twice _ le_rfl]
    exact d.pass_best q hb
  rw [rank_trunc]
  exact hr.2 t hb _

theorem pick_exists {q : ℕ} (hr : d.Ready q s) : ∃ t, d.Pick q s t := by
  classical
  obtain ⟨b,hb⟩ := d.min_F
  have ex : ∃ n, ∃ r, d.Eligible q s r ∧ rank r (d.width q) = n :=
    ⟨_,_,d.eligible_best hr (t := b) hb,rfl⟩
  obtain ⟨a,ha,he⟩ := Nat.find_spec ex
  refine ⟨a,ha,fun u hu => before_of_rank ha.1 ?_⟩
  rw [he]
  exact Nat.find_min' ex ⟨u,hu,rfl⟩

theorem pick_ready {q : ℕ} (hr : d.Ready q s) (hp : d.Pick q s t) : d.Ready (q+1) t := by
  refine ⟨?_,fun a ha => before_of_rank hp.1.1 ?_⟩
  · have ht := congrArg (trunc (d.width (q+1))) hp.1.1
    rw [trunc_twice _ (d.inc.monotone (Nat.le_succ q)),hp.1.1] at ht
    exact ht.symm
  · have hn := hp.2 _ (d.eligible_best hr ha) (d.width q)
    rwa [rank_trunc] at hn

def origin : Bits := fun _ => false

theorem start : d.Ready 0 origin := by
  have hz (m : ℕ) : trunc m origin = origin := by funext j; simp [trunc,origin]
  exact ⟨hz _,fun a _ => before_of_rank (hz 0) (by simp [rank])⟩

def run : (q : ℕ) → {s // d.Ready q s}
| 0 => ⟨origin, d.start⟩
| q+1 =>
    let h := (run q).property
    let e := d.pick_exists h
    ⟨e.choose, d.pick_ready h e.choose_spec⟩

def seq (q : ℕ) := (d.run q).val

theorem rule (q : ℕ) : d.Pick q (d.seq q) (d.seq (q+1)) :=
  (d.pick_exists (d.run q).property).choose_spec

theorem limit_least :
    ∃ a, Tendsto d.seq atTop (𝓝 a) ∧ d.best a ∧ ∀ r, d.best r → Before a r := by
  obtain ⟨a,ha,he⟩ := stable d.seq (fun i => (d.rule i).1.2.2)
  refine ⟨a,ha,fun t => ?_,fun r hr n => ?_⟩
  · have hl := (d.F_cont.tendsto a).comp (ha.comp (tendsto_add_atTop_nat 1))
    have hu : Tendsto (fun q => d.F t + 4*η q) atTop (𝓝 (d.F t)) := by
      simpa using (eta_lim.const_mul 4).const_add (d.F t)
    exact le_of_tendsto_of_tendsto hl hu (.of_forall fun q => d.passing q (d.rule q).1.2.1 t)
  · obtain ⟨q,hq⟩ := (he n).exists
    rw [← hq]
    exact (d.run q).property.2 r hr n

theorem same_limit (e : Data) (hf : d.F = e.F) :
    ∃ a, Tendsto d.seq atTop (𝓝 a) ∧ Tendsto e.seq atTop (𝓝 a) ∧ d.best a := by
  obtain ⟨a,ha,h1,h2⟩ := d.limit_least
  obtain ⟨b,hb,g1,g2⟩ := e.limit_least
  have hh : ∀ s, d.best s ↔ e.best s := by intro s; unfold best; rw [hf]
  have eq := before_unique (h2 b ((hh b).mpr g1)) (g2 a ((hh a).mp h1))
  exact ⟨a,ha,eq.symm ▸ hb,h1⟩

/-- Abstract form of (4.5): domination works in both directions, even if the map
    from policies to descriptions cannot be computed. -/
theorem comparison {P : Type} (J : P → ℝ) (decode : Bits → P)
    (drop : ∀ r, J (decode r) ≤ d.F r) (represent : ∀ p, ∃ r, d.F r ≤ J p) :
    ∃ a, Tendsto d.seq atTop (𝓝 a) ∧ J (decode a) = d.F a ∧
      (∀ p, J (decode a) ≤ J p) ∧ (∀ q p, d.z q - η q/2 ≤ J p) := by
  obtain ⟨a,ha,hb,_⟩ := d.limit_least
  have lb (p : P) : d.F a ≤ J p := by
    obtain ⟨s,hs⟩ := represent p
    exact (hb s).trans hs
  exact ⟨a,ha,le_antisymm (drop a) (lb _),fun p => (drop a).trans (lb p),
      fun q p => (d.lower q a).trans (lb p)⟩

theorem finite_tests {P : Type} (J : P → ℝ) (decode : Bits → P)
    (drop : ∀ r, J (decode r) ≤ d.F r) (represent : ∀ p, ∃ r, d.F r ≤ J p)
    (exactRep : ∀ p, (∀ v, J p ≤ J v) → ∃ r, decode r = p ∧ d.F r ≤ J p) (p : P) :
    (∀ v, J p ≤ J v) ↔ ∃ r, decode r = p ∧ ∀ q, d.pass q r := by
  constructor
  · intro h
    obtain ⟨r,he,hr⟩ := exactRep p h
    exact ⟨r,he,(d.all_tests r).mpr (fun t => hr.trans ((h _).trans (drop t)))⟩
  · rintro ⟨r,rfl,hr⟩ v
    obtain ⟨s,hs⟩ := represent v
    exact (drop r).trans (((d.all_tests r).mp hr s).trans hs)
end Data
end Wits.Search

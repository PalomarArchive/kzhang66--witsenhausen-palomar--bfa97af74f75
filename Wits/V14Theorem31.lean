/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.OracleProgram
public import Wits.BitConclusion

@[expose] public section

/-!
A self-contained statement of v14, Theorem 3.1, using the imported Gaussian
model. Stage n in a table means q = n+1 in the paper. The initial all-zero
stream is indexed by zero, hence the stream for this table has index n+1.
The control at the first stage is the signal minus the input.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
open Parameters Search Grid

set_option maxHeartbeats 2200000

/-- Both errors use the same initial state. In the second error each receiver
is fed its own signal, with one and the same realization of the noise. -/
structure ActionLimits (p : Parameters) (s d : ℕ → ℝ → ℝ) (t u : ℝ → ℝ) : Prop where
  finite₁ : ∀ n, Integrable (fun x => ((s n x - x) - (t x - x))^2) p.source
  finite₂ : ∀ n, Integrable (fun w : ℝ × ℝ =>
    (d n (s n w.1 + w.2) - u (t w.1 + w.2))^2) (p.source.prod noise)
  first : Tendsto (fun n => ∫ x, ((s n x - x) - (t x - x))^2 ∂p.source)
    atTop (𝓝 0)
  second : Tendsto (fun n => ∫ w, (d n (s n w.1 + w.2) - u (t w.1 + w.2))^2
    ∂p.source.prod noise) atTop (𝓝 0)

/-- This version spells out the two integrability obligations. It cannot
derive a convergence statement from Lean's value of a divergent integral. -/
theorem action_limits {p : Parameters} {s d : ℕ → ℝ → ℝ} {t u : ℝ → ℝ}
    (hs : ∀ n, Admissible p.source (s n) (d n)) (ht : Admissible p.source t u)
    (h : Tendsto (fun n => p.mse (s n) (d n) t u) atTop (𝓝 0)) :
    ActionLimits p s d t u := by
  have shift (a b x : ℝ) : a-x-(b-x) = a-b := by ring
  have hi (n) := p.loss2_int (hs n) ht
  let f := fun (n : ℕ) (w : ℝ × ℝ) => (s n w.1 - t w.1)^2
  let g := fun (n : ℕ) (w : ℝ × ℝ) => (d n (s n w.1+w.2) - u (t w.1+w.2))^2
  have hf (n) : Integrable (f n) (p.source.prod noise) := by
    have h1 := (hs n).sig
    have h2 := ht.sig
    refine (hi n).mono' ?_ (.of_forall fun w => ?_)
    · apply Measurable.aestronglyMeasurable; unfold f; fun_prop
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f n w from sq_nonneg _)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hg (n) : Integrable (g n) (p.source.prod noise) := by
    have h1 := (hs n).sig
    have h2 := ht.sig
    have h3 := (hs n).recv
    have h4 := ht.recv
    refine (hi n).mono' ?_ (.of_forall fun w => ?_)
    · apply Measurable.aestronglyMeasurable; unfold g; fun_prop
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g n w from sq_nonneg _)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨?_, hg, ?_, ?_⟩
  · intro n
    simpa [shift, f]
      using (hf n).integral_prod_left
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
    have e : (∫ x, (s n x-t x)^2 ∂p.source) = ∫ w, f n w ∂p.source.prod noise := by
      rw [integral_prod _ (hf n)]
      simp [f]
    simp only [shift, e]
    exact integral_mono (hf n) (hi n) (fun _ => le_add_of_nonneg_right (sq_nonneg _))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun n => integral_mono (hg n) (hi n) (fun _ => le_add_of_nonneg_left (sq_nonneg _)))

/-- All clauses concern one sequence of pairs and one limit pair. -/
structure Conclusion (p : Parameters) (s d : ℕ → ℝ → ℝ)
    (L U : ℕ → ℚ) (t u : ℝ → ℝ) : Prop where
  stage : ∀ n, RationalStep (s n) ∧ RationalStep (d n) ∧ Admissible p.source (s n) (d n) ∧
    (L n:ℝ) ≤ p.optimum ∧ p.optimum ≤ p.cost (s n) (d n) ∧
    p.cost (s n) (d n) ≤ (U n:ℝ) ∧ (U n:ℝ)-L n ≤ (1/2:ℝ)^(n+1)
  accuracy : ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → let n := stageFor ε - 1
    p.cost (s n) (d n) - p.optimum ≤ ε
  rightAverage : ∀ x : ℝ, ∃ A : ℕ → ℝ,
    (∀ j, Tendsto (fun n => (2:ℝ)^j * (∫ z in x..x+(1/2:ℝ)^j, s n z-z)) atTop (𝓝 (A j))) ∧
    Tendsto A atTop (𝓝 (t x-x))
  receiver : ∀ y, Tendsto (fun n => d n y) atTop (𝓝 (u y))
  admissible : Admissible p.source t u
  optimal : p.cost t u = p.optimum
  global : ∀ v g, Admissible p.source v g → p.cost t u ≤ p.cost v g
  actions : ActionLimits p s d t u
  signal : ∀ x, ContinuousAt t x ∨ (∃ a : ℚ, x = a) → Tendsto (fun n => s n x) atTop (𝓝 (t x))
  localUniform : ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, |y| ≤ M → |d n y-u y| < ε
  costLimit : Tendsto (fun n => p.cost (s n) (d n)) atTop (𝓝 p.optimum)

theorem from_guarantees {p : Parameters} {s d : ℕ → ℝ → ℝ} {L U : ℕ → ℚ} {t u : ℝ → ℝ}
    (h : p.Guarantees s d L U t u) : Conclusion p s d L U t u := by
  obtain ⟨st, acc, ha, ho, glob, hc, hm, _, hs, hu, hd, hr⟩ := h
  exact ⟨st, acc, hr, hd, ha, ho, glob, action_limits (fun n => (st n).2.2.1) ha hm,
    hs, hu, hc⟩

/-- Lemma 3.2. The competitor may be any admissible pair. -/
theorem comparison (p : Parameters) :
    (∀ r, p.F r ≥ p.cost (p.T r) (p.d r) ∧ p.cost (p.T r) (p.d r) ≥ p.optimum) ∧
    (∀ s d, Admissible p.source s d → ∃ r, p.F r ≤ p.cost s d) ∧
    sInf (range p.F) = p.optimum := p.lemma_4_2

/-- Eq. (3.6). The tables and rational score depend on the finite word only.
The arbitrary completion r occurs in the comparison and the local estimates. -/
theorem uniform_3_6 {p : Parameters} {a : Oracle.Plant} (m : Oracle.Matches a p)
    (n : ℕ) (v : Machine.Word (Oracle.width a n)) (r : Bits)
    (hr : ∀ i < Oracle.width a n, r i = Machine.bits v i) :
    let z := Oracle.scores a n v
    let s := Oracle.sent a n (Oracle.rad a n) (Machine.bits v)
    let d := Oracle.received a n (Oracle.rad a n) (Machine.bits v)
    p.orderedModel.Evaluation n (Oracle.rad a n) r z s d ∧
    |(z:ℝ) - p.orderedModel.F r| ≤ η n/2 ∧ p.cost s d ≤ (z:ℝ) + η n/2 := by
  intro z s d
  have hw : 2*(gridN (Oracle.rad a n))^2 ≤ Oracle.width a n := by
    unfold Oracle.width
    gcongr
    exact ((Oracle.plan m.ordered).dimensions n).1
  have hev : p.orderedModel.Evaluation n (Oracle.rad a n) r z s d :=
    Oracle.verified_grid m (q := n) (m := Oracle.rad a n) (r := r) (s := Machine.bits v)
      ((Oracle.plan m.ordered).cutoff_checks n)
      (agree_rank fun i hi => hr i (hi.trans_le hw))
  refine ⟨hev, hev.score.trans ?_, hev.cost.trans ?_⟩ <;> unfold tau <;> linarith [eta_pos n]

/-- This is the lower-bound direction of the finite search, before taking
the infimum over admissible policies. It uses the prefix of the stream
representing the competitor, which need not be the selected prefix. -/
theorem lower_against_any {p : Parameters} {a : Oracle.Plant} (m : Oracle.Matches a p)
    (n : ℕ) {s d : ℝ → ℝ} (ha : Admissible p.source s d) :
    (Oracle.lo a n : ℝ) ≤ p.cost s d := by
  obtain ⟨r, hr⟩ := (comparison p.orderedModel).2.1 s d ha
  let v := Machine.take (Oracle.width a n) r
  have hh : ∀ i < Oracle.width a n, r i = Machine.bits v i := by
    intro i hi
    rw [Machine.bits, dif_pos hi]
    rfl
  have e := (uniform_3_6 m n v r hh).2.1
  have hmin : Machine.minScore (Oracle.scores a n) ≤ Oracle.scores a n v :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hcast := (Rat.cast_le (K := ℝ)).mpr hmin
  unfold Oracle.lo Machine.lower
  push_cast
  rw [Machine.delta_eq]
  exact le_trans (by linarith [(abs_le.mp e).2] :
    (Machine.minScore (Oracle.scores a n):ℝ) - η n / 2 ≤ p.orderedModel.F r) hr

/-- The rational machine really uses the nonempty constrained minimum.
Every finite block stabilizes and the very same limiting code minimizes F. -/
structure Selection (p : Parameters) (seq : ℕ → Bits) (r : Bits) : Prop where
  monotone : ∀ n, Before (seq n) (seq (n+1))
  stable : ∀ l, ∀ᶠ n in atTop, trunc l (seq n) = trunc l r
  minimizes : p.F r = p.optimum

theorem selection {p : Parameters} {b : p.Plan} (w : b.Output) {r : Bits}
    (h : Tendsto (Machine.run w.scores) atTop (𝓝 r)) :
    Selection p (Machine.run w.scores) r := by
  have eq : Machine.run w.scores = w.e.seq := funext (Machine.identical_selection w.rational_input)
  rw [eq] at h ⊢
  refine ⟨fun n => (w.e.rule n).1.2.2, eventual_trunc h, ?_⟩
  obtain ⟨a,ha,hbest,_⟩ := w.e.limit_least
  have same : a = r := tendsto_nhds_unique ha h
  rw [same] at hbest
  change ∀ v, w.e.F r ≤ w.e.F v at hbest
  rw [w.obj] at hbest
  refine le_antisymm (p.below_optimum ?_) ((p.decoded r).2.2.trans (p.decoded r).2.1)
  intro s d had
  obtain ⟨v, hv⟩ := p.every_competitor had
  exact (hbest v).trans hv

theorem never_empty {p : Parameters} {a : Oracle.Plant} (m : Oracle.Matches a p) (n : ℕ) :
    (Machine.numbers n (Oracle.scores a n) (Oracle.choose a n)).Nonempty := by
  have h := ((Oracle.output m).selected_prefix n).1
  rw [Oracle.program_scores] at h
  exact h

/-- One interface for every pair of positive reals supplied by approximations.
There is no input giving an optimizer, a score, a convergence rate or a grid. -/
def RealOutput (p : Parameters) (a : Oracle.Plant) (m : Oracle.Matches a p) : Prop :=
  let w := Oracle.output m
  (∀ n x y, (Oracle.first a n x:ℝ) = w.U n x ∧ (Oracle.second a n y:ℝ) = w.d n y) ∧
  (∀ n s d, Admissible p.source s d → (Oracle.lo a n:ℝ) ≤ p.cost s d) ∧
  (∀ n, (Machine.numbers n (Oracle.scores a n) (Oracle.choose a n)).Nonempty) ∧
  (∃ r, Tendsto (Oracle.choose a) atTop (𝓝 r) ∧ Selection p.orderedModel (Oracle.choose a) r ∧
    (∀ t, p.orderedModel.F t = p.optimum → Before r t) ∧
    Conclusion p w.U w.d (Oracle.lo a) (Oracle.hi a) (p.orderedModel.T r) (p.orderedModel.d r))

theorem real_output {p : Parameters} {a : Oracle.Plant} (m : Oracle.Matches a p) :
    RealOutput p a m := by
  obtain ⟨r,hr,hl,hg⟩ := Oracle.construction m
  have sel : Selection p.orderedModel (Oracle.choose a) r := by
    unfold Oracle.choose
    rw [← Oracle.program_scores m]
    apply selection
    rw [Oracle.program_scores]
    exact hr
  exact ⟨Oracle.laws m, fun n _ _ ha => lower_against_any m n ha, never_empty m,
    r, hr, sel, hl, from_guarantees hg⟩

/-- The paper only asks for b ≥ 1. Asking for b = n+1 also covers a
request for accuracy 1 at the internal index n = 0. -/
def NameOf (f : ℕ → ℚ) (x : ℝ) : Prop :=
  ∀ b : ℕ, 0 < b → |(f b:ℝ) - x| ≤ (1/2:ℝ)^b

theorem shift_name {f : ℕ → ℚ} {x : ℝ} (h : NameOf f x) (n : ℕ) :
    ((|(f (n+1):ℝ)-x|) ≤ (1/2:ℝ)^n) :=
  (h (n+1) (Nat.succ_pos _)).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n))

/-- v14, Theorem 3.1, general parameters. -/
theorem theorem_3_1 (k σ : ℝ) (hk : 0 < k) (hs : 0 < σ)
    (f g : ℕ → ℚ) (hf : NameOf f k) (hg : NameOf g σ) :
    let p : Parameters := ⟨k,σ,hk,hs,RationalOrder.states⟩
    let m := Oracle.entered p (fun n => f (n+1)) (fun n => g (n+1)) (shift_name hf) (shift_name hg)
    RealOutput p _ m := by
  intro p m
  exact real_output m

/-- Every real has such rational names as a mathematical object. The search
uses the supplied name. This lemma does not assert computability of every real. -/
theorem name_exists (x : ℝ) : ∃ f, NameOf f x := by
  have h (n : ℕ) : ∃ a : ℚ, x < (a:ℝ) ∧ (a:ℝ) < x + (1/2:ℝ)^n :=
    exists_rat_btwn (lt_add_of_pos_right x (by positivity))
  choose f hf using h
  refine ⟨f, fun b _ => ?_⟩
  rw [abs_of_pos (sub_pos.mpr (hf b).1)]
  linarith [(hf b).2]

/-- With no name in the hypotheses: existence for every positive k and σ.
All the table, pointwise, mean-square and optimality clauses hold together. -/
theorem all_positive_parameters (k σ : ℝ) (hk : 0 < k) (hs : 0 < σ) :
    let p : Parameters := ⟨k,σ,hk,hs,RationalOrder.states⟩
    ∃ s d L U t u, Conclusion p s d L U t u := by
  intro p
  obtain ⟨f,hf⟩ := name_exists k
  obtain ⟨g,hg⟩ := name_exists σ
  obtain ⟨_, _, _, _, _, _, _, hc⟩ := theorem_3_1 k σ hk hs f g hf hg
  exact ⟨_,_,_,_,_,_,hc⟩

open BitCost

/-- Charge an actual exhaustive scan. The enumeration is complete and has
no duplicates. The endpoints and the next stream are checked by equality,
not assumed as properties of a cost model. -/
def CountedScan (k : ℚ) {σ : ℚ} (hs : 0 < σ) (H T S : ℕ) : Prop :=
  ∀ n, ∃ A : List (Machine.Word (Quad.widthQ k hs n)), AllWords A ∧
    let r := BitCost.sweep n (Quad.inputs k hs n) (Quad.selectQ k hs n) A
    let W := peak n (Quad.widthQ k hs n) (allowanceAt S n)
    r.lo = Quad.lowerQ k hs n ∧ r.hi = Quad.upperQ k hs n ∧
    r.keep.toFinset = Quad.listQ k hs n ∧ r.next = Quad.selectQ k hs (n+1) ∧
    Fits r.lo W ∧ Fits r.hi W ∧
    allowanceAt H n + A.length*(allowanceAt T n + allowanceAt S n) + r.visits*block W ≤
      stageWork (Quad.widthQ k hs n) H T S n

theorem check_scan {k σ : ℚ} {hs : 0 < σ} {H T S : ℕ}
    (h : Rates k hs H T S) : CountedScan k hs H T S := by
  intro n
  let A := (Machine.words (Quad.widthQ k hs n)).toList
  have ha : AllWords A := ⟨fun x => by simp [A,Machine.words], Finset.nodup_toList _⟩
  exact ⟨A, ha, h.sweep n A ha⟩

/-- v14, Theorem 3.1, fixed rational parameters. The bit bound is expressed
in the project's rational-arithmetic cost semantics, with descriptions,
widths and scores for the very same program as the returned bounds. -/
theorem theorem_3_1_rational (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    let p : Parameters := ⟨k,σ,by exact_mod_cast hk,by exact_mod_cast hs,RationalOrder.states⟩
    let w := Quad.outputQ p (k := k) (σ := σ) rfl rfl hs
    (∀ n x y, (Quad.firstLaw k hs n x:ℝ) = w.U n x ∧ (Quad.secondLaw k hs n y:ℝ) = w.d n y) ∧
    (∃ r, Tendsto (Quad.selectQ k hs) atTop (𝓝 r) ∧
      Selection p.orderedModel (Quad.selectQ k hs) r ∧
      (∀ t, p.orderedModel.F t = p.optimum → Before r t) ∧
      Conclusion p w.U w.d (Quad.lowerQ k hs) (Quad.upperQ k hs)
        (p.orderedModel.T r) (p.orderedModel.d r)) ∧
    StrictMono (Quad.sizeQ k hs) ∧ (∃ D, ∀ n, Quad.sizeQ k hs n ≤ D*(n+1)) ∧
    (∃ H T S C : ℕ, BitCost.Rates k hs H T S ∧ CountedScan k hs H T S ∧
      ∀ n, BitCost.through k hs H T S n ≤ 2^(C*(n+1)^2)) := by
  intro p w
  obtain ⟨⟨r,hr,hl,hg⟩,hb⟩ :=
    BitCost.theorem_4_1_bits (p := p) (k := k) (σ := σ) rfl rfl hs
  obtain ⟨_,_,hm,hn,_⟩ :=
    BitCost.lemma_4_3_bits (p := p) (k := k) (σ := σ) rfl rfl hs
  have sel : Selection p.orderedModel (Quad.selectQ k hs) r := by
    unfold Quad.selectQ
    rw [← Quad.inputs_exact p (k := k) (σ := σ) rfl rfl hs]
    apply selection
    rw [Quad.inputs_exact]
    exact hr
  obtain ⟨H,T,S,C,rates,budget⟩ := hb
  exact ⟨Quad.read_laws p (k := k) (σ := σ) rfl rfl hs,
    ⟨r,hr,sel,hl,from_guarantees hg⟩,hm,hn,H,T,S,C,rates,check_scan rates,budget⟩

/-- The inner reconstruction formula uses finite Lebesgue integrals on every bounded interval. -/
theorem table_integrable {f : ℝ → ℝ} (h : RationalStep f) (a b : ℝ) :
    IntervalIntegrable (fun x => f x - x) volume a b := by
  obtain ⟨M,hM⟩ := (h.finite.image (fun y : ℝ => |y|)).bddAbove
  have bound (x) : ‖f x‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact hM (mem_image_of_mem _ (mem_range_self x))
  have hi : IntervalIntegrable (fun _ => M) volume a b := intervalIntegrable_const
  have hj : IntervalIntegrable f volume a b :=
    ⟨hi.1.mono' h.meas.aestronglyMeasurable (.of_forall bound),
     hi.2.mono' h.meas.aestronglyMeasurable (.of_forall bound)⟩
  exact hj.sub (continuous_id.intervalIntegrable _ _)

/-- Original control coordinates. This corollary exposes the measures,
information pattern, objective, admissibility and quantifier over competitors.
The controls here are obtained from the very same sequence in Conclusion. -/
theorem optimal_controls (k σ : ℝ) (hk : 0 < k) (hs : 0 < σ) :
    let p : Parameters := ⟨k,σ,hk,hs,RationalOrder.states⟩
    let μ := gaussianReal 0 (⟨σ^2,sq_nonneg _⟩ : NNReal)
    let ν := gaussianReal 0 1
    let error := fun (a b : ℝ → ℝ) (w : ℝ × ℝ) =>
      (w.1 + a w.1 - b (w.1 + a w.1 + w.2))^2
    let feasible := fun (a b : ℝ → ℝ) => Measurable a ∧ Measurable b ∧
      Integrable (fun x => (a x)^2) μ ∧ Integrable (error a b) (μ.prod ν)
    let cost := fun (a b : ℝ → ℝ) =>
      k^2 * (∫ x, (a x)^2 ∂μ) + ∫ w, error a b w ∂μ.prod ν
    ∃ u₁ u₂ : ℝ → ℝ, feasible u₁ u₂ ∧
      (∀ a b, feasible a b → cost u₁ u₂ ≤ cost a b) ∧
      (∃ s d L U, Conclusion p s d L U (fun x => x + u₁ x) u₂ ∧
        (∀ n x j, IntervalIntegrable (fun z => s n z - z) volume x (x+(1/2:ℝ)^(j:ℕ))) ∧
        (∀ x : ℝ, ∃ A : ℕ → ℝ, (∀ j, Tendsto (fun n => (2:ℝ)^j *
          (∫ z in x..x+(1/2:ℝ)^j, s n z-z)) atTop (𝓝 (A j))) ∧ Tendsto A atTop (𝓝 (u₁ x))) ∧
        (∀ y, Tendsto (fun n => d n y) atTop (𝓝 (u₂ y)))) := by
  intro p μ ν error feasible cost
  obtain ⟨s,d,L,U,t,u,h⟩ := all_positive_parameters k σ hk hs
  let u₁ := fun x => t x - x
  have et : (fun x => x + u₁ x) = t := by funext x; unfold u₁; ring
  have err : error u₁ u = squareErr t u := by
    change squareErr (fun x => x + u₁ x) u = _
    rw [et]
  refine ⟨u₁,u,⟨h.admissible.sig.sub measurable_id,h.admissible.recv,h.admissible.effort,?_⟩,
    ?_,s,d,L,U,?_,fun n x j => table_integrable (h.stage n).1 _ _,h.rightAverage,h.receiver⟩
  · rw [err]
    exact h.admissible.est
  · rintro a b ⟨ha,hb,ia,ib⟩
    let v := fun x => x+a x
    have e : (fun x => (v x-x)^2) = (fun x => (a x)^2) := by funext x; simp [v]
    have had : Admissible p.source v b := by
      refine ⟨measurable_id.add ha,hb,?_,ib⟩
      rw [e]
      exact ia
    have eql : cost u₁ u = p.cost t u := by unfold cost; rw [err]; rfl
    have eqr : cost a b = p.cost v b := by
      unfold Parameters.cost J
      rw [e]
      rfl
    rw [eql,eqr]
    exact h.global v b had
  · rw [et]
    exact h

/-- The least code is independent of the finite evaluation plan within
the proved specification. This is not uniqueness of all optimal policies.
The existential quantifier is deliberately outside both universal ones. -/
theorem common_limit (p : Parameters) :
    ∃ r : Bits, p.orderedModel.F r = p.optimum ∧
      (∀ z, p.orderedModel.F z = p.optimum → Before r z) ∧
      ∀ (b : p.orderedModel.Plan) (w : b.Output),
        Tendsto (Machine.run w.scores) atTop (𝓝 r) ∧
        Conclusion p w.U w.d (fun n => Machine.lower n (w.scores n))
          (fun n => Machine.upper n (w.scores n)) (p.orderedModel.T r) (p.orderedModel.d r) := by
  obtain ⟨_, w, r, hr, lr, _⟩ := p.theorem_4_1_grid
  have er := (selection w hr).minimizes
  refine ⟨r, er, lr, ?_⟩
  intro b v
  obtain ⟨s, hs, ls, gs⟩ := p.plan_guarantees v
  have es := (selection v hs).minimizes
  have same : s = r := before_unique (ls r er) (lr s es)
  subst s
  exact ⟨hs, from_guarantees gs⟩
end Wits.Gaussian.V14

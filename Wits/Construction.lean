/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.Actions
public import Wits.Digits
public import Wits.Bridge

@[expose] public section
/- Combined conditional version of the construction. The arguments 'drop',
   'represent' and 'implement', and the error field of 'd', are the precise
   places where the application to Witsenhausen still requires work. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Wits.Search.Data

theorem global_bounds (d : Data) {P : Type} (J : P → ℝ) (decode : Bits → P)
    (tables : ℕ → Bits → P)
    (drop : ∀ s, J (decode s) ≤ d.F s)
    (represent : ∀ p, ∃ r, d.F r ≤ J p)
    (implement : ∀ q s, J (tables q s) ≤ d.scoreAt q s + η q/2) :
    ∃ a, Tendsto d.seq atTop (𝓝 a) ∧ d.best a ∧ (∀ r, d.best r → Before a r) ∧
      (∀ p, J (decode a) ≤ J p) ∧
      (∀ q, let L := d.z q - η q/2
            let U := d.z q + 7*η q/2
            L ≤ J (decode a) ∧ J (decode a) ≤ J (tables q (d.seq (q+1))) ∧
              J (tables q (d.seq (q+1))) ≤ U ∧ U-L ≤ (1/2:ℝ)^(q+1)) ∧
      Tendsto (fun q => J (tables q (d.seq (q+1)))) atTop (𝓝 (J (decode a))) := by
  obtain ⟨a,ha,hbest,hfirst⟩ := d.limit_least
  have hf (p : P) : d.F a ≤ J p := by
    obtain ⟨s,hs⟩ := represent p
    exact (hbest s).trans hs
  have ho (p : P) := (drop a).trans (hf p)
  have hw (q) := d.enclosure q (d.seq (q+1)) (d.rule q).1.2.1 _ (implement q _)
  refine ⟨a,ha,hbest,hfirst,ho,fun q => ⟨((hw q).1 a).trans (hf _),ho _,(hw q).2⟩,?_⟩
  have hup : Tendsto (fun q => J (decode a)+4*η q) atTop (𝓝 (J (decode a))) := by
    simpa using (eta_lim.const_mul 4).const_add (J (decode a))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
  · exact fun q => ho _
  · intro q
    have h := (hw q).2.1
    change J (tables q (d.seq (q+1))) ≤ J (decode a)+4*η q
    linarith [(hw q).1 a,hf (decode a)]

theorem pass_limit (d : Data) {r : ℕ → Bits} {a : Bits} {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) (hr : Tendsto r atTop (𝓝 a))
    (hp : ∀ n, d.pass (q n) (r n)) : d.best a := by
  intro t
  have h := (d.F_cont.tendsto a).comp hr
  have he : Tendsto (fun n => d.F t+4*η (q n)) atTop (𝓝 (d.F t)) := by
    simpa [Function.comp_def] using ((eta_lim.comp hq).const_mul 4).const_add (d.F t)
  exact le_of_tendsto_of_tendsto h he (.of_forall fun n => d.passing _ (hp n) t)

theorem pointwise_formula {T : ℝ → ℝ} {V : ℕ → ℝ → ℝ} (hm : Monotone T)
    (hr : ∀ x, Tendsto T (𝓝[>] x) (𝓝 (T x)))
    (hv : ∀ n, Measurable (V n))
    (ha : ∀ᵐ z ∂volume, Tendsto (fun n => V n z) atTop (𝓝 (T z)))
    {b : ℝ → ℝ} (hb : Continuous b) (hg : ∀ n z, |V n z-z| ≤ b z) (x : ℝ) :
    ∃ A : ℕ → ℝ, (∀ j, Tendsto (fun q => (2:ℝ)^j *
      (∫ t in x..x+(1/2:ℝ)^j, V q t-t)) atTop (𝓝 (A j))) ∧
      Tendsto A atTop (𝓝 (T x-x)) := by
  refine ⟨_, ?_, Wits.Actions.right_average hm x (hr x)⟩
  intro j
  have h := Wits.Actions.inner_average x ((1/2:ℝ)^j) hv ha hb hg
  apply h.congr'
  refine .of_forall fun q => ?_
  unfold Wits.Actions.average
  simp only [one_div, inv_pow, div_eq_mul_inv,inv_inv,one_mul,mul_comm]
end Wits.Search.Data

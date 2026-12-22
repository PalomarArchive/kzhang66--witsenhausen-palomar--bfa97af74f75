/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpExponent

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}
open Central
variable {i : Bool} {c : jumps T} {C : Finset (jumps T)} {r e b : ℝ}

def jumpAction (p : Parameters) (T : ℝ → ℝ) (i : Bool) (c : jumps T) :=
  if i then Real.sqrt (∫ z, (p.fit T (T c.1+z)-p.fit T (leftSignal T c.1+z))^2 ∂noise)
  else width c
def seriesTerm (p : Parameters) (T : ℝ → ℝ) (i : Bool) (c : jumps T) :=
  dens p c.1*jumpAction p T i c^4/width c

theorem series_id (p : Parameters) (T : ℝ → ℝ) (i : Bool) :
    seriesTerm p T i = priceQ p T i := by
  ext c
  have h : jumpAction p T i c ^2 = amp2 p T i c := by
    cases i
    · exact (dist_first _ _ _).symm
    exact Real.sq_sqrt (dist_min true (p.fit T) (T c.1) (leftSignal T c.1))
  rw [seriesTerm,show (4:ℕ)=2*2 by decide,pow_mul,h,priceQ]

def modulus (p : Parameters) (T h : ℝ → ℝ) (e : ℝ) :=
  sSup {y : ℝ | ∃ S d, Admissible p.source S d ∧ p.cost S d ≤ p.optimum+e ∧
    p.obs S = p.obs T ∧ y = p.act S d T h}

theorem modulus_same {V : ℝ → ℝ} (he : same p.source T h V (p.fit V)) :
    modulus p T h = M p V := by
  have ho : p.obs T = p.obs V := congrArg density (Measure.map_congr he.1)
  have ha (S d : ℝ → ℝ) : p.act S d T h = p.act S d V (p.fit V) := by
    unfold act
    have h1 : (∫ x, (S x-T x)^2 ∂p.source) = ∫ x, (S x-V x)^2 ∂p.source := by
      apply integral_congr_ae
      filter_upwards [he.1] with x hx;rw [hx]
    have h2 : (∫ w, (executed S d w-executed T h w)^2 ∂p.source.prod noise) =
        ∫ w, (executed S d w-executed V (p.fit V) w)^2 ∂p.source.prod noise := by
      apply integral_congr_ae
      filter_upwards [he.2] with w hw;rw [hw]
    rw [h1,h2]
  ext e
  unfold modulus M
  congr 1
  ext y
  constructor
  · rintro ⟨S,d,hs,hc,hp,rfl⟩
    exact ⟨S,d,hs,hp.trans ho,by unfold delta;linarith,ha S d⟩
  rintro ⟨S,d,hs,hp,hc,rfl⟩
  exact ⟨S,d,hs,by unfold delta at hc;linarith,hp.trans ho.symm,(ha S d).symm⟩

theorem theorem_4_8 (ha : Admissible p.source T h) (ho : p.cost T h = p.optimum) :
    ∃ V ∈ p.canonical, same p.source T h V (p.fit V) ∧
      (∀ i, Summable (seriesTerm p V i)) ∧
      Tendsto (fun e => modulus p T h e ^4/e) (𝓝[>] 0)
        (𝓝 (2/p.k^2 * max (∑' c, seriesTerm p V false c) (∑' c, seriesTerm p V true c))) ∧
      ((jumps V).Nonempty → ∀ α A : ℝ, 1/4 < α →
        ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ S, Admissible p.source S (p.fit V) ∧
          p.obs S = p.obs V ∧ p.cost S (p.fit V) ≤ p.optimum+e ∧
          A*e^α < p.act S (p.fit V) V (p.fit V)) := by
  obtain ⟨r,hr,he⟩ := p.exact_optimal_rep ha ho
  obtain ⟨ht,hv⟩ := p.in_canonical hr
  rw [← hv] at he
  refine ⟨_,ht,he,fun i => by rw [series_id];exact jumps_summable ht i,?_,exponent_optimal ht⟩
  rw [modulus_same he,series_id,series_id,mul_max_of_nonneg _ _ (div_nonneg (by norm_num) p.Kpos.le)]
  exact sharp_limit ht

end Wits.Gaussian.Sharp

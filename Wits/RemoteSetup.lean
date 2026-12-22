/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.TraceCheck
public import Wits.RandomSeeds
public import Wits.Tails

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Remote
open Parameters
set_option maxHeartbeats 1600000
/- Appendix B. Work with an arbitrary selector of the minimizing row,
   including a reflected selector that may have the opposite continuity. -/
def rate (p : Parameters) : ℝ := 1/p.σ^2
def slope (d : ℝ) := (1-d^2)/2
def target (d : ℝ) := 1+d-d^2
def cone (d : ℝ) := 1.001*d
def cutoff (d : ℝ) := slope d + Real.sqrt (d+(slope d)^2)
def window (d : ℝ) := d^2/2

structure Policy (p : Parameters) (T h : ℝ → ℝ) : Prop where
  adm : Admissible p.source T h
  best : p.cost T h = p.optimum
  opt : ∀ x, Opt (p.k^2) (R h) x (T x)
  sig : ∀ x, |T x| ≤ 2*|x|+2*p.σ
  recv : ∀ y, |h y| ≤ 2*|y|+2*p.σ
  fit : h = post (p.source.map T)

theorem rate_pos (p : Parameters) : 0 < rate p := by
  have := p.hs;unfold rate;positivity

theorem cutoff_below {d : ℝ} (hd : 0 < d) (hu : d ≤ 0.0402) :
    cutoff d < target d := by
  have h1 : 0 < target d - slope d := by unfold target slope;nlinarith
  have h2 : d + (slope d)^2 < (target d - slope d)^2 := (Tail.decay hd hu).2
  exact add_lt_of_lt_sub_left (by exact (Real.sqrt_lt' h1).mpr h2)

structure Design (d b t : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 0.0402
  gate : cutoff d < b
  low : b < target d
  extra : d < t
  margin : (d+(slope d)^2)*t ≤ d*(b-slope d)^2
  late : t ≤ d*(1+window d)^2
  miss : t ≤ d+(target d-b)^2

theorem design_exists {d : ℝ} (hd : 0 < d) (hu : d ≤ 0.0402) :
    ∃ b t : ℝ, Design d b t := by
  obtain ⟨b,hb,hb'⟩ := exists_between (cutoff_below hd hu)
  have hm : d+(slope d)^2 < (b-slope d)^2 := by
    have hs : Real.sqrt (d+(slope d)^2) < b-slope d := lt_sub_left_of_add_lt hb
    exact (Real.sq_sqrt (by positivity : 0 ≤ d+(slope d)^2)).symm.trans_lt
      (pow_lt_pow_left₀ hs (by positivity) (by decide))
  have he : d < d*(b-slope d)^2/(d+(slope d)^2) :=
    (lt_div_iff₀ (by positivity)).mpr (mul_lt_mul_of_pos_left hm hd)
  have hl : d < d*(1+window d)^2 :=
    lt_mul_of_one_lt_right hd (one_lt_pow₀ (by unfold window;linarith [sq_pos_of_pos hd]) (by decide))
  have hs : d < d+(target d-b)^2 := lt_add_of_pos_right _ (sq_pos_of_pos (sub_pos.mpr hb'))
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min he (lt_min hl hs))
  obtain ⟨h1,h2,h3⟩ := le_min_iff.mp ht'.le |>.imp_right le_min_iff.mp
  exact ⟨b,t,hd,hu,hb,hb',ht,(mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp h1),h2,h3⟩

theorem constants {d b t : ℝ} (h : Design d b t) :
    0 < slope d ∧ slope d < b ∧ 1 < target d ∧ target d < 2 ∧
    0 < window d ∧ window d ≤ target d-1 ∧ target d-1 < d-window d := by
  have hd := h.pos
  have hu := h.small
  have hb : slope d < b := lt_trans (lt_add_of_pos_right _ (by positivity)) h.gate
  unfold target slope window at *
  refine ⟨?_,hb,?_,?_,?_,?_,?_⟩ <;> nlinarith [sq_pos_of_pos hd]
end Wits.Gaussian.Remote

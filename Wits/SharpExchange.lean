/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SharpActions

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Sharp
open Parameters Trace Gain Observe
set_option maxHeartbeats 2600000
variable {p : Parameters} {S T h d : ℝ → ℝ} {x u v : ℝ}
variable {ι : Type} {C : Finset ι} {a t : ι → ℝ} {w : ℝ → ℝ}

def costQ (p : Parameters) (T : ℝ → ℝ) (t u : ℝ) :=
  2*p.k^2*(quant p (u+t)-quant p u)*(T (quant p (u+t))-T (quant p u))
def actQ (p : Parameters) (T : ℝ → ℝ) (i : Bool) (t u : ℝ) :=
  2*dist2 i (p.fit T) (T (quant p (u+t))) (T (quant p u))

theorem net_cost (p : Parameters) (T : ℝ → ℝ) (r u : ℝ) :
    table p T (toll p T) u (u+r)+table p T (toll p T) (u+r) u = costQ p T r u := by
  unfold table toll row costQ
  ring
theorem net_act (p : Parameters) (T : ℝ → ℝ) (i : Bool) (r u : ℝ) :
    table p T (termF i (p.fit T) T) u (u+r)+table p T (termF i (p.fit T) T) (u+r) u =
    actQ p T i r u := by
  unfold table termF actQ
  rw [dist_swap i _ (T (quant p u)),two_mul]

theorem exchange_values (ht : T ∈ p.canonical) (hl : ∀ i ∈ C, legal (a i) (t i))
    (hs : separate C a t) (hw : Shuffle C a t w) :
    delta p (relabel p w T) (p.fit T) =
      ∑ j ∈ C, ∫ u in loB (a j) (t j), costQ p T (t j) u ∧
    ∀ i, actionPart p i (relabel p w T) (p.fit T) T (p.fit T) =
      ∑ j ∈ C, ∫ u in loB (a j) (t j), actQ p T i (t j) u := by
  have ha := (relabel_valid ht hw.law).1
  constructor
  · have hh := toll_total ha ht
    rw [← hh.2,relabel_integral (p := p) (T := T) (F := toll p T) hl hs hw
      (by intro;unfold toll;ring) hh.1]
    simp only [exchangePay,net_cost]
  intro i
  have hh := part_pair ha ht.1 i
  rw [← hh.2,relabel_integral (p := p) (T := T) (F := termF i (p.fit T) T)
    hl hs hw (fun x => dist_self ..) hh.1]
  simp only [exchangePay,net_act]

theorem pair_int {s r : ℝ} (hl : legal s r) {F : ℝ → ℝ → ℝ}
    (hi : Integrable (fun x => F x (relabel p (flipB s r) T x)) p.source) :
    IntegrableOn (fun u => table p T F u (u+r)+table p T F (u+r) u) (loB s r) := by
  apply (block_pay (w := flipB s r) (G := table p T F) hl (fun _ _ => rfl) _).1
  apply (transfer_U hi).1.congr
  filter_upwards [ae_restrict_mem (show MeasurableSet unitI from measurableSet_Ioo)] with u hu
  rw [relabel_read p _ T hu,table]

theorem net_int (ht : T ∈ p.canonical) {s r : ℝ} (hl : legal s r) :
    IntegrableOn (costQ p T r) (loB s r) ∧ ∀ i, IntegrableOn (actQ p T i r) (loB s r) := by
  have ha := (relabel_valid ht (flip_push hl)).1
  constructor
  · simpa only [net_cost] using pair_int (p := p) (T := T) (F := toll p T) hl (toll_total ha ht).1
  intro i
  simpa only [net_act] using pair_int (p := p) (T := T)
    (F := termF i (p.fit T) T) hl (part_pair ha ht.1 i).1

end Wits.Gaussian.Sharp

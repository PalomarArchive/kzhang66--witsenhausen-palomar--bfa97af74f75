/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.StageTotal

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Stage
open Parameters TableBound Transfer Wide
set_option maxHeartbeats 1050000
variable {w t x z a b y d k D : ℝ} {n : ℕ} {μ : Measure ℝ} {p : Parameters} {S h : ℝ → ℝ}
variable {F : ℝ × ℝ → ℝ} {B : ℝ} {q r : ℝ × ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Trace Gain
variable {T : ℝ → ℝ} {u v ε L γ M η : ℝ}
variable {c s l o α ρ β R₀ : ℝ}
open Real (exp log arctan)
variable {f g : ℝ → ℝ}
variable {δ : ℝ} {G : Set ℝ} {C : Finset ℝ}
open Central

def billAt (S f g : ℝ → ℝ) (x : ℝ) := (x-S x)^2+(f (S x)+g (S x))
def debit (p : Parameters) (b δ : ℝ) := b^3*p.maxDensity/3 + (b+δ+1)*δ

theorem integral_cover (hl : Layout G f g α b δ)
    (hi : Integrable (billAt S f g) p.source)
    (hG : ∀ᵐ x ∂p.source, 0 ≤ f (S x)+g (S x) ∧ (f (S x)+g (S x) < b^2/4 → S x ∈ G)) :
    b^2/12-debit p b δ ≤ ∫ x, billAt S f g x ∂p.source := by
  let L := b^2/4-(b+δ+1)*δ
  let F := fun x => L-billAt S f g x
  have hF : Integrable F p.source := (integrable_const _).sub hi
  let J := fun n : ℕ => Icc (-(n:ℝ)) n
  have h1 : Monotone J := fun i j hj => Icc_subset_Icc
    (neg_le_neg (by exact_mod_cast hj)) (by exact_mod_cast hj)
  have ht := tendsto_setIntegral_of_monotone (fun n => measurableSet_Icc) h1 hF.integrableOn
  have he : (⋃ n, J n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n,abs_le.mp hn.le⟩
  rw [he,setIntegral_univ] at ht
  have hh : (∫ x, F x ∂p.source) ≤ b^2/6*(1+2*b*p.maxDensity) := by
    apply le_of_tendsto ht
    filter_upwards with n
    obtain ⟨C,hc⟩ := finite_centers hl (n+b+δ)
    have hu := sum_cap p hl (C := C) (fun v hv => ((hc v).mp hv).1)
    apply le_trans _ ((setIntegral_le_integral (s := J n) hu.1 (.of_forall (fun x =>
      Finset.sum_nonneg (fun _ _ => cap_nn _ _ _ _)))).trans hu.2)
    apply setIntegral_mono_ae_restrict hF.integrableOn hu.1.integrableOn
    rw [EventuallyLE,ae_restrict_iff' (show MeasurableSet (J n) from measurableSet_Icc)]
    filter_upwards [hG] with x hx hy
    exact pointwise hl hc (abs_le.mpr hy) hx.1 hx.2
  unfold F L at hh
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at hh
  unfold debit
  linarith

end Wits.Gaussian.Stage

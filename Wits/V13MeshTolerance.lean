/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.V13MeshDynamic

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V13.Design.Mesh
open Parameters Search V11 Central Refit Stage
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
variable {p : Parameters} {s t n i j m N : ℕ} {ε δ : ℝ}

variable {R : Route}

theorem add_up (hc : Chain s j R) {f g : ℕ → ℕ → ℝ}
    (h : ∀ x y, x ≤ y → y ≤ j → f x y ≤ g x y + δ) :
    total f R ≤ total g R + s*δ := by
  induction hc with
  | start => simp [total]
  | @add s i j Q _ hij ih =>
    have ht := ih (fun x y hxy hy => h x y hxy (hy.trans hij))
    rw [total_step,total_step]
    push_cast
    linarith only [ht,h i j hij le_rfl]

theorem total_cast (c : Matrix) (R : Route) :
    total (fun x y => (c x y:ℝ)) R = (↑(total (α := ℚ) c R):ℝ) := by
  induction R with
  | nil => simp [total]
  | cons e Q ih =>
    obtain ⟨x,y⟩ := e
    rw [total_step,total_step,ih,Rat.cast_add]

theorem mesh_error (c : Matrix) {f g : ℕ → ℕ → ℝ}
    (h₁ : ∀ x y, x ≤ y → y ≤ N → f x y ≤ (c x y:ℝ) + δ)
    (h₂ : ∀ x y, x ≤ y → y ≤ N → (c x y:ℝ) ≤ g x y + ε) (hc : Chain (s+1) N R) :
    total f (solve c N s).2 ≤ total g R + ((s:ℝ)+1)*(δ+ε) := by
  obtain ⟨ht,he,hu⟩ := backtrack c N s
  have hl := add_up ht h₁
  have hr := add_up hc h₂
  rw [total_cast] at hl hr
  rw [he] at hu
  push_cast at hl hr
  linarith only [hl,hr,Rat.cast_le (K := ℝ) |>.mpr (hu R hc)]

theorem m_budget (hm : 3 ≤ m) (hd : δ = 1/(m:ℝ)^6/(4*m))
    {u v : ℝ} (h : u ≤ v + (((m-3:ℕ):ℝ)+1)*(δ+(δ+δ))) :
    u < v + 1/(m:ℝ)^6 := by
  have ht : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl : 0 < δ := hd.symm ▸ (show (0:ℝ) < 1/(m:ℝ)^6/(4*m) by positivity)
  have he : (4*(m:ℝ))*δ = 1/(m:ℝ)^6 := by rw [hd,mul_div_cancel₀ _ (by positivity)]
  have hs : ((m-3:ℕ):ℝ)+1 ≤ m := by exact_mod_cast (show m-3+1 ≤ m by omega)
  linarith only [h,he,mul_le_mul_of_nonneg_right hs hl.le,mul_pos ht hl]

end Wits.Gaussian.V13.Design.Mesh

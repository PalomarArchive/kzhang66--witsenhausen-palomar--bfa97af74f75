/- Palomar registration copy of the existing v14 formalization.
Source revision f0e003c66effc42237cb3acd7bde676f989f5a29. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
public import Wits.SecondPack
public import Wits.SecondBlock0
public import Wits.SecondBlock1
public import Wits.SecondBlock2
public import Wits.SecondBlock3
public import Wits.SecondBlock4
public import Wits.SecondBlock5

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Second
open Parameters
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
open Central Trace

def band (a b : ℕ) := ∀ k, a ≤ k → k < b → test k = true

theorem band_small {a n : ℕ} (hh : many a n = true) : band a (a+n) := by
  induction n with
  | zero => intro k hk h;omega
  | succ n ih =>
    rw [many,Bool.and_eq_true] at hh
    intro k hk h
    rcases eq_or_ne k (a+n) with rfl|hd
    · exact hh.1
    exact ih hh.2 _ hk (by omega)

theorem merge_band {a b c : ℕ} (x : band a b) (y : band b c) : band a c := by
  intro k hk h
  exact if h' : k < b then x k hk h' else y k (not_lt.mp h') h

theorem grid_all : band 0 270 :=
  (merge_band (merge_band (merge_band (merge_band (merge_band (band_small group_000)
   (merge_band (band_small group_005)
   (band_small group_010)))
   (merge_band (band_small group_015)
   (merge_band (band_small group_020)
   (band_small group_025))))
   (merge_band (merge_band (band_small group_030)
   (merge_band (band_small group_035)
   (band_small group_040)))
   (merge_band (merge_band (band_small group_045)
   (band_small group_050))
   (merge_band (band_small group_055)
   (band_small group_060)))))
   (merge_band (merge_band (merge_band (band_small group_065)
   (merge_band (band_small group_070)
   (band_small group_075)))
   (merge_band (merge_band (band_small group_080)
   (band_small group_085))
   (merge_band (band_small group_090)
   (band_small group_095))))
   (merge_band (merge_band (band_small group_100)
   (merge_band (band_small group_105)
   (band_small group_110)))
   (merge_band (merge_band (band_small group_115)
   (band_small group_120))
   (merge_band (band_small group_125)
   (band_small group_130))))))
   (merge_band (merge_band (merge_band (merge_band (band_small group_135)
   (merge_band (band_small group_140)
   (band_small group_145)))
   (merge_band (band_small group_150)
   (merge_band (band_small group_155)
   (band_small group_160))))
   (merge_band (merge_band (band_small group_165)
   (merge_band (band_small group_170)
   (band_small group_175)))
   (merge_band (merge_band (band_small group_180)
   (band_small group_185))
   (merge_band (band_small group_190)
   (band_small group_195)))))
   (merge_band (merge_band (merge_band (band_small group_200)
   (merge_band (band_small group_205)
   (band_small group_210)))
   (merge_band (merge_band (band_small group_215)
   (band_small group_220))
   (merge_band (band_small group_225)
   (band_small group_230))))
   (merge_band (merge_band (band_small group_235)
   (merge_band (band_small group_240)
   (band_small group_245)))
   (merge_band (merge_band (band_small group_250)
   (band_small group_255))
   (merge_band (band_small group_260)
   (band_small group_265)))))))

theorem strict_price {k : ℕ} (hk : k < 270) :
    0.167754 < rate (total k 150)/50 := by
  have h := of_decide_eq_true (grid_all k (Nat.zero_le _) hk)
  have h' : (167754:ℝ)*5000000000000000000 < 1000000*162*(total k 150:ℝ) := by
    exact_mod_cast h
  unfold rate
  linarith only [h']

end Wits.Gaussian.Second

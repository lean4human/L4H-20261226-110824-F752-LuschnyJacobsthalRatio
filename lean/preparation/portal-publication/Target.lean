import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas

def luschnyScaled : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 9
  | n + 3 => 3 * luschnyScaled (n + 2) + 8 * luschnyScaled (n + 1)

def wishpool_target_prop : Prop :=
  Filter.Tendsto (fun n : ℕ => (luschnyScaled n : ℝ) / (luschnyScaled (n + 1) : ℝ))
    Filter.atTop (nhds (2 / (Real.sqrt 41 + 3))) ∧
    2 / (Real.sqrt 41 + 3) = (Real.sqrt 41 - 3) / 16

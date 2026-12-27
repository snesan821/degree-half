import Half.Game
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Strictly positive price vectors, called tests in the paper. -/

namespace Half
variable {V : Type} {p q : V → ℝ}
def Pos (p : V → ℝ) := ∀ i, 0 < p i
lemma Pos.plus (hp : Pos p) (hq : Pos q) : Pos (p + q) := fun i => add_pos (hp i) (hq i)
lemma Pos.scale (hp : Pos p) {c : ℝ} (hc : 0 < c) : Pos (c • p) := fun i => mul_pos hc (hp i)
end Half

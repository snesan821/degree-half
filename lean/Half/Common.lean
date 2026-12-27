import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
namespace Half
noncomputable section
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

/-- total price of an edge -/
def pe (p : V → ℝ) (e : Sym2 V) : ℝ := Sym2.lift ⟨fun i j => p i + p j, fun _ _ => add_comm _ _⟩ e
/-- conductance: the cheaper end -/
def ce (p : V → ℝ) (e : Sym2 V) : ℝ := Sym2.lift ⟨fun i j => min (p i) (p j), fun _ _ => min_comm _ _⟩ e
/-- squared difference along an edge -/
def sq (z : V → ℝ) (e : Sym2 V) : ℝ := Sym2.lift ⟨fun i j => (z i - z j) ^ 2, fun i j => by ring⟩ e
/-- Dirichlet energy with conductances min(p i, p j), every edge once -/
def energy (F : Finset (Sym2 V)) (p z : V → ℝ) : ℝ := ∑ e ∈ F, ce p e * sq z e
/-- a finite simple board of maximum degree at most d -/
def Board (d : ℕ) (F : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ F, ¬ e.IsDiag) ∧ ∀ v, (F.filter (fun e => v ∈ e)).card ≤ d
end
end Half

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The game on a finite set of labels. Labels are the moves. The incidence map sends a label
to its vertices. It need not be injective and its values may be empty. -/

namespace Half
open Finset
noncomputable section
variable {V E : Type} [DecidableEq V]

def degree (H : E → Finset V) (X : Finset E) (v : V) : ℕ :=
  (X.filter (fun e => v ∈ H e)).card

def taken (H : E → Finset V) (X : Finset E) (v : V) : ℝ := degree H X v

def Reply (left R : Finset E) : Prop :=
  (left = ∅ ∧ R = ∅) ∨ ∃ f ∈ left, R = {f}

/-- Breaker can keep `C` now and after every later round. Maker chooses any free label.
Breaker must reply if a label remains. -/
inductive Keeps [DecidableEq E] (C : Finset E → Finset E → Finset E → Prop) :
    Finset E → Finset E → Finset E → Prop where
  | intro {F M B : Finset E} (now : C F M B) (R : E → Finset E)
      (legal : ∀ e ∈ F, Reply (F.erase e) (R e))
      (later : ∀ e ∈ F, Keeps C ((F.erase e) \ R e) (insert e M) (B ∪ R e)) :
      Keeps C F M B

lemma Keeps.weaken [DecidableEq E] {C C' : Finset E → Finset E → Finset E → Prop}
    {F M B : Finset E} (go : Keeps C F M B) (weak : ∀ F M B, C F M B → C' F M B) :
    Keeps C' F M B := by
  induction go with
  | intro now R legal _ ih => exact .intro (weak _ _ _ now) R legal ih

end
end Half

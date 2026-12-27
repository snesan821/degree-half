import Half.Value

/-! Tests on empty boards, empty edges, a single edge, a triangle and parallel edges. -/

namespace Half.Checks
open Finset

def lead (H : E → Finset V) [DecidableEq V] (w : ℤ) (_F M B : Finset E) : Prop :=
  ∀ v, (degree H M v : ℤ) - degree H B v ≤ w

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- A last move by Maker is not answered. -/
lemma last {C : Finset E → Finset E → Finset E → Prop} {e : E} {M B : Finset E}
    (h : Keeps C {e} M B) : C ∅ (insert e M) B := by
  cases h with
  | intro _ R legal later =>
    have r : R e = ∅ := by simpa [Reply] using legal e (mem_singleton_self e)
    have k := later e (mem_singleton_self e)
    simp only [r, erase_singleton, sdiff_empty, union_empty] at k
    cases k with
    | intro now => exact now

/-- One edge gives Maker a lead of one. -/
def edge (_ : Unit) : Finset (Fin 2) := {0, 1}

example : ¬ Keeps (lead edge 0) {()} ∅ ∅ := by
  intro h
  exact absurd (last h 0) (by decide)

/-- Breaker must reply while a label is free. -/
example : ¬ Reply ({0, 1} : Finset (Fin 2)) ∅ := by simp [Reply]

/-- The triangle with edges opposite to 0, 1 and 2 -/
def triangle (i : Fin 3) : Finset (Fin 3) := univ.erase i

/-- After one round on the triangle Maker's last move gives a lead of two at some vertex. -/
lemma lose {e f g : Fin 3} (h : e ≠ f ∧ e ≠ g ∧ f ≠ g) :
    ¬ Keeps (lead triangle 1) {g} {e} {f} := by
  intro k
  have key : ∀ e f g : Fin 3, e ≠ f ∧ e ≠ g ∧ f ≠ g →
      ¬ ∀ v, (degree triangle {g, e} v : ℤ) - degree triangle {f} v ≤ 1 := by decide
  exact key e f g h (last k)

example : ¬ Keeps (lead triangle 1) univ ∅ ∅ := by
  intro h
  cases h with
  | intro _ R legal later =>
    have l := legal 0 (mem_univ _)
    have k := later 0 (mem_univ _)
    rcases l with ⟨bad, _⟩ | ⟨f, hf, eq⟩
    · exact absurd bad (by decide)
    rw [eq] at k
    simp only [empty_union, insert_empty_eq] at k
    fin_cases f
    · simp at hf
    · exact lose (e := 0) (f := 1) (g := 2) (by decide) k
    · exact lose (e := 0) (f := 2) (g := 1) (by decide) k

/-- Two distinct labels with the same vertex set give two moves. Breaker gets one. -/
example : Keeps (fun F _ B => F = ∅ → 1 ≤ degree (fun _ : Bool => ({()} : Finset Unit)) B ())
    univ ∅ ∅ := by
  refine .intro (fun h => absurd h (by decide)) (fun e => {!e})
    (fun e _ => .inr ⟨!e, by cases e <;> decide, rfl⟩) fun e _ => ?_
  refine .intro (fun _ => ?_) (fun _ => ∅) (fun f hf => ?_) (fun f hf => ?_)
  · cases e <;> decide
  · exact absurd hf (by revert e f; decide)
  · exact absurd hf (by revert e f; decide)

-- There is no opening move on an empty board. The initial condition is still required.
example : Keeps (lead edge 0) ∅ ∅ ∅ := by
  exact .intro (by intro v; simp [degree]) (fun _ => ∅) (by simp) (by simp)

example : ¬ Keeps (lead edge (-1)) ∅ ∅ ∅ := by
  intro h
  cases h with
  | intro now => exact absurd (now 0) (by decide)

-- A label with no vertices takes a turn and scores nothing, even on a board with no vertices.
example : Keeps (fun F M B => F = ∅ → M = {()} ∧ B = ∅ ∧
    ∀ v : Empty, degree (fun _ : Unit => (∅ : Finset Empty)) M v = 0) {()} ∅ ∅ := by
  refine .intro (by simp) (fun _ => ∅) (by simp [Reply]) ?_
  intro e he
  obtain rfl := mem_singleton.mp he
  simp only [erase_singleton, sdiff_empty, union_empty]
  exact .intro (by simp) (fun _ => ∅) (by simp) (by simp)

end Half.Checks

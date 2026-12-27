import Half.Common

namespace Half
noncomputable section

variable {V : Type} [DecidableEq V]

def taken (S : Finset (Sym2 V)) (v : V) : ℝ :=
  ((S.filter (fun e => v ∈ e)).card : ℝ)

def Safe (w : ℝ) (M B : Finset (Sym2 V)) : Prop :=
  ∀ v : V, taken M v - taken B v ≤ w

def Reply (left R : Finset (Sym2 V)) : Prop :=
  (left = ∅ ∧ R = ∅) ∨ ∃ f ∈ left, R = {f}

inductive Holds (w : ℝ) :
    Finset (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V) → Prop where
  | done {M B} (ok : Safe w M B) : Holds w ∅ M B
  | play {F M B : Finset (Sym2 V)}
      (ne : F.Nonempty) (ok : Safe w M B)
      (R : Sym2 V → Finset (Sym2 V))
      (legal : ∀ e ∈ F, Reply (F.erase e) (R e))
      (again : ∀ e ∈ F,
        Holds w ((F.erase e) \ R e) (insert e M) (B ∪ R e)) :
      Holds w F M B

def bound (d : ℕ) : ℝ :=
  2800 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.log (d : ℝ)

def Target : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v : V, G.degree v ≤ d) →
      Holds (bound d) G.edgeFinset ∅ ∅

end
end Half

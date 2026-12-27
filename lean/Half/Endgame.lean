import Half.Game
namespace Half
open Finset
variable {V : Type} [DecidableEq V] {F M B X : Finset (Sym2 V)} {w : ℝ}

abbrev Goal (V : Type) := Finset (Sym2 V) → Finset (Sym2 V) → Prop

/-- Dual finite game trees with terminal payoff only. -/
inductive Defends (Q : Goal V) : Finset (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V) → Prop
  | done {M B : Finset (Sym2 V)} (win : Q M B) : Defends Q ∅ M B
  | play {F M B : Finset (Sym2 V)} (ne : F.Nonempty)
      (R : Sym2 V → Finset (Sym2 V)) (legal : ∀ e ∈ F, Reply (F.erase e) (R e))
      (all : ∀ e ∈ F, Defends Q ((F.erase e) \ R e) (insert e M) (B ∪ R e)) : Defends Q F M B

inductive Attains (P : Goal V) : Finset (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V) → Prop
  | done {M B : Finset (Sym2 V)} (win : P M B) : Attains P ∅ M B
  | play {F M B : Finset (Sym2 V)} (e : Sym2 V) (he : e ∈ F)
      (all : ∀ R, Reply (F.erase e) R → Attains P ((F.erase e) \ R) (insert e M) (B ∪ R)) :
      Attains P F M B

variable {P Q : Goal V}

lemma Attains.meet (h : Attains P F M B) (k : Defends Q F M B) :
    ∃ A D, P A D ∧ Q A D := by
  induction h with
  | done win =>
    cases k with
    | done ok => exact ⟨_,_,win,ok⟩
    | play ne => simp at ne
  | play e he _ ih =>
    cases k with
    | done => simp at he
    | play _ R legal all => exact ih (R e) (legal e he) (all e he)

structure Position (X F M B : Finset (Sym2 V)) : Prop where
  all : F ∪ M ∪ B = X
  fm : Disjoint F M
  fb : Disjoint F B
  mb : Disjoint M B
  count : B.card ≤ M.card

lemma begin_play (X : Finset (Sym2 V)) : Position X X ∅ ∅ := by constructor <;> simp

lemma Position.next (h : Position X F M B) {e : Sym2 V} {R : Finset (Sym2 V)}
    (he : e ∈ F) (hr : Reply (F.erase e) R) :
    Position X ((F.erase e) \ R) (insert e M) (B ∪ R) := by
  have r : R ⊆ F.erase e ∧ R.card ≤ 1 := by
    rcases hr with ⟨_,rfl⟩|⟨f,hf,rfl⟩
    · simp
    exact ⟨singleton_subset_iff.mpr hf, by simp⟩
  have sub : ∀ f ∈ R, f ≠ e ∧ f ∈ F := fun f hf => mem_erase.mp (r.1 hf)
  have fm := disjoint_left.mp h.fm
  have fb := disjoint_left.mp h.fb
  have mb := disjoint_left.mp h.mb
  constructor
  · rw [← h.all]
    ext
    simp only [mem_union,mem_insert,mem_sdiff,mem_erase]
    grind
  · rw [disjoint_left]; simp only [mem_sdiff,mem_erase,mem_insert]; grind
  · rw [disjoint_left]; simp only [mem_sdiff,mem_erase,mem_union]; grind
  · rw [disjoint_left]; simp only [mem_union,mem_insert]; grind
  rw [card_insert_of_notMem (fm he)]
  exact (card_union_le _ _).trans (Nat.add_le_add h.count r.2)

lemma Position.exhausted (h : Position X ∅ M B) : M ∪ B = X := by simpa using h.all

lemma Position.sum (h : Position X ∅ M B) (v : V) : taken M v + taken B v = taken X v := by
  rw [← h.exhausted]
  unfold taken
  rw [filter_union,card_union_of_disjoint (h.mb.mono (filter_subset _ _) (filter_subset _ _)),
    Nat.cast_add]

lemma Attains.of_all (goal : ∀ M B, Position X ∅ M B → P M B) (h : Position X F M B) :
    Attains P F M B := by
  induction F using Finset.strongInductionOn generalizing M B with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|⟨e,he⟩
    · exact .done (goal _ _ h)
    refine .play e he fun R hr => ih _ ?_ (h.next he hr)
    exact ⟨sdiff_subset.trans (erase_subset _ _),fun s => notMem_erase e F (mem_sdiff.mp (s he)).1⟩

lemma Holds.defend (h : Holds w F M B)
    (goal : ∀ M B, Position X ∅ M B → Safe w M B → Q M B) (k : Position X F M B) :
    Defends Q F M B := by
  induction h with
  | done ok => exact .done (goal _ _ k ok)
  | play ne _ R legal _ ih =>
    exact .play ne R legal fun e he => ih e he (k.next he (legal e he))

end Half

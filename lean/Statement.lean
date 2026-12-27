import Half.Minimum

/-!
# The Maker-Breaker degree game: what is proved

This is the only file you have to read. It defines the game, states the theorem
and its corollary, and prints the axioms the proofs use. Every name in the statements is
defined here or in Mathlib. The proofs are in the folder `Half`.

A board is the edge set of a finite simple graph. Edges are elements of `Sym2 V`,
that is, unordered pairs of vertices. A position is given by three finite sets of
edges, always in this order: the free edges, Maker's edges, Breaker's edges.
At the start all edges are free. Maker moves first.

For readers new to Lean:

* `Finset X` is the type of finite sets of elements of `X`, and `S.card` is the size of `S`.
* `insert e S` is `S` with `e` added, `S.erase e` is `S` with `e` removed, `S \ T` is the
  difference and `{f}` is the set with the one element `f`.
* `S.filter (fun e => v ∈ e)` is the set of those `e` in `S` that contain `v`.
* `(x : ℝ)` reads a natural number `x` as a real number. `Real.log` is the natural logarithm.
* `G.edgeFinset` is the edge set of the graph `G`, and `G.degree v` is the degree of `v`.
* `IsGreatest A D` says that `D` lies in `A` and that no element of `A` is larger.
* `[Fintype V]` says that `V` is finite. `DecidableEq` and `DecidableRel` are technical and
  restrict nothing.
-/

namespace DegreeGame
open Finset

variable {V : Type} [DecidableEq V]

/-! ## The game -/

/-- The number of edges at the vertex `v` in the set `S`. -/
def degree (S : Finset (Sym2 V)) (v : V) : ℕ :=
  (S.filter (fun e => v ∈ e)).card

/-- What Breaker may take when the edges in `free` are left after Maker's move.
Breaker takes exactly one of them. If none is left, Breaker takes nothing. -/
def LegalReply (free taken : Finset (Sym2 V)) : Prop :=
  (free = ∅ ∧ taken = ∅) ∨ ∃ f ∈ free, taken = {f}

/-- Breaker can play so that the condition `C` holds now and after every later round.
In words: `C` holds now, and for each free edge `e` that Maker may take there is a
legal reply after which Breaker can again keep `C`. With no free edge left, only the
condition now remains. Following these replies is a strategy for Breaker, and it works
against every play of Maker. -/
inductive BreakerKeeps
    (C : Finset (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V) → Prop) :
    Finset (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V) → Prop
  | intro {free maker breaker : Finset (Sym2 V)}
      (now : C free maker breaker)
      (reply : Sym2 V → Finset (Sym2 V))
      (legal : ∀ e ∈ free, LegalReply (free.erase e) (reply e))
      (later : ∀ e ∈ free,
        BreakerKeeps C (free.erase e \ reply e) (insert e maker) (breaker ∪ reply e)) :
      BreakerKeeps C free maker breaker

/-- Maker, who is to move, can force the condition `C` on Maker's edges at the end of
the game. In words: the game is over and `C` holds, or Maker has a free edge `e` such
that after every legal reply Maker can still force `C`. -/
inductive MakerForces (C : Finset (Sym2 V) → Prop) :
    Finset (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V) → Prop
  | finished {maker breaker : Finset (Sym2 V)} (holds : C maker) :
      MakerForces C ∅ maker breaker
  | move {free maker breaker : Finset (Sym2 V)} (e : Sym2 V) (isFree : e ∈ free)
      (later : ∀ reply, LegalReply (free.erase e) reply →
        MakerForces C (free.erase e \ reply) (insert e maker) (breaker ∪ reply)) :
      MakerForces C free maker breaker

/-! ## Links to the definitions used in the proof

These lemmas are checked by Lean like everything else. You can skip them. -/

private lemma degree_eq (S : Finset (Sym2 V)) (v : V) : Half.taken S v = degree S v := rfl

private lemma of_holds {w : ℝ} {F M B : Finset (Sym2 V)} (h : Half.Holds w F M B) :
    BreakerKeeps (fun _ M B => ∀ v, (degree M v : ℝ) - degree B v ≤ w) F M B := by
  induction h with
  | done ok => exact .intro ok (fun _ => ∅) (by simp) (by simp)
  | play _ ok R legal _ ih => exact .intro ok R legal ih

private lemma of_defends {Q : Half.Goal V} {F M B : Finset (Sym2 V)}
    (h : Half.Defends Q F M B) : BreakerKeeps (fun F M B => F = ∅ → Q M B) F M B := by
  induction h with
  | done win => exact .intro (fun _ => win) (fun _ => ∅) (by simp) (by simp)
  | play ne R legal _ ih => exact .intro (fun h => absurd h ne.ne_empty) R legal ih

private lemma forces_iff {C : Finset (Sym2 V) → Prop} {F M B : Finset (Sym2 V)} :
    MakerForces C F M B ↔ Half.Attains (fun M _ => C M) F M B := by
  constructor <;> intro h
  · induction h with
    | finished holds => exact .done holds
    | move e he _ ih => exact .play e he ih
  · induction h with
    | done win => exact .finished win
    | play e he _ ih => exact .move e he ih

private lemma scores_eq (X : Finset (Sym2 V)) :
    {n : ℕ | MakerForces (fun maker => ∃ v, n ≤ degree maker v) X ∅ ∅} = Half.scores X := by
  ext n
  simp only [Set.mem_ofPred_eq, forces_iff, Half.scores, degree_eq, Nat.cast_le]

private lemma isGreatest {d : ℕ} (hd : 2 ≤ d) [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree d) :
    IsGreatest {n : ℕ | MakerForces (fun maker => ∃ v, n ≤ degree maker v) G.edgeFinset ∅ ∅}
      (Half.value G.edgeFinset) := by
  rw [scores_eq]
  obtain ⟨mem, low, _⟩ := Half.regular hd G hG
  refine ⟨mem, fun n hn => le_csSup ?_ hn⟩
  by_contra unbounded
  have zero : Half.value G.edgeFinset = 0 := by
    rw [Half.value, csSup_of_not_bddAbove unbounded, csSup_empty, Nat.bot_eq_zero]
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [zero, Nat.cast_zero] at low
  linarith

/-! ## Theorem 1 -/

/-- **Theorem 1.** Let `d ≥ 2` and let `G` be a finite simple graph of maximum degree at
most `d`. Maker moves first. Breaker can play so that at the start and after every round,
at every vertex, Maker's degree minus Breaker's degree is at most `2800 d^(3/4) log d`.
A last move by Maker without a reply counts as a round. The logarithm is natural. -/
theorem maximum_degree (d : ℕ) (hd : 2 ≤ d)
    (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, G.degree v ≤ d) :
    BreakerKeeps
      (fun _free maker breaker => ∀ v,
        (degree maker v : ℝ) - (degree breaker v : ℝ)
          ≤ 2800 * (d : ℝ) ^ (3 / 4 : ℝ) * Real.log d)
      G.edgeFinset ∅ ∅ :=
  of_holds (one_half d hd V G hG)

/-! ## Corollary 2 -/

/-- **Corollary 2, regular graphs.** Let `d ≥ 2` and let `G` be a nonempty finite simple
`d`-regular graph. There is a largest number `D` such that Maker can force degree at least
`D` at some vertex at the end, and `d/2 ≤ D ≤ d/2 + 1400 d^(3/4) log d`. -/
theorem regular_graphs (d : ℕ) (hd : 2 ≤ d)
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree d) :
    ∃ D : ℕ,
      IsGreatest {n : ℕ | MakerForces (fun maker => ∃ v, n ≤ degree maker v)
        G.edgeFinset ∅ ∅} D ∧
      (d : ℝ) / 2 ≤ D ∧
      (D : ℝ) ≤ (d : ℝ) / 2 + 1400 * (d : ℝ) ^ (3 / 4 : ℝ) * Real.log d :=
  ⟨_, isGreatest hd G hG, (Half.regular hd G hG).2⟩

/-- **Corollary 2, the limit.** `D/d` tends to `1/2` uniformly over all these graphs: for
every `δ > 0` there is a `d₀` such that `|D/d - 1/2| < δ` for every `d ≥ d₀` and every
nonempty finite simple `d`-regular graph, whatever its number of vertices. -/
theorem uniform_limit (δ : ℝ) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀,
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj], G.IsRegularOfDegree d →
      ∀ D : ℕ,
        IsGreatest {n : ℕ | MakerForces (fun maker => ∃ v, n ≤ degree maker v)
          G.edgeFinset ∅ ∅} D →
        |(D : ℝ) / d - 1 / 2| < δ := by
  obtain ⟨d₀, h⟩ := Filter.eventually_atTop.mp (Half.uniform_half hδ)
  refine ⟨max d₀ 2, fun d hd V _ _ _ G _ hG D hD => ?_⟩
  rw [hD.unique (isGreatest ((le_max_right _ _).trans hd) G hG)]
  exact h d ((le_max_left _ _).trans hd) V G hG

/-- **Corollary 2, minimum degree.** Let `d ≥ 2` and let `G` be a finite simple graph of
minimum degree at least `d`. Maker moves first. Breaker can play so that at the end Breaker
has at least `d/2 - 1400 d^(3/4) log d` edges at every vertex. -/
theorem minimum_degree (d : ℕ) (hd : 2 ≤ d)
    (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, d ≤ G.degree v) :
    BreakerKeeps
      (fun free _maker breaker => free = ∅ → ∀ v,
        (d : ℝ) / 2 - 1400 * (d : ℝ) ^ (3 / 4 : ℝ) * Real.log d ≤ (degree breaker v : ℝ))
      G.edgeFinset ∅ ∅ :=
  of_defends (Half.minimum_degree hd G hG)

end DegreeGame

/-! ## Axioms

`lake build` prints one line for each theorem. Each must list exactly `propext`,
`Classical.choice` and `Quot.sound`, the three standard axioms of Lean and Mathlib.
An unfinished proof would show up here as `sorryAx`. -/

#print axioms DegreeGame.maximum_degree
#print axioms DegreeGame.regular_graphs
#print axioms DegreeGame.uniform_limit
#print axioms DegreeGame.minimum_degree

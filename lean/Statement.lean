import Half.LargeRank
import Half.TestLimit
import Half.Checks

/-!
# The Maker-Breaker degree game: what is proved

This file defines the game, states Theorems 1–3, Corollary 4 and Proposition 16,
and prints the axioms their proofs use. Theorem 17 is stated in `CoverStatement.lean` and
Theorem 18 on infinite graphs in the folder `Infinite`. Every name in the statements is defined here or in
Mathlib. The proofs are in the folder `Half`.

A board is a finite set `X` of labels together with a map `H` that sends each label to a
finite set of vertices. The labels are the moves. Two labels may have the same vertices, and
a label may have no vertex. This is a finite hypergraph in which repeated edges are allowed.
For a graph the labels are its edges and `H` sends an edge to its two ends.

A position is given by three finite sets of labels, always in this order: the free labels,
Maker's labels, Breaker's labels. At the start all labels of the board are free.
Maker moves first. An empty board has no rounds. An empty edge is still a move.
The value on a nonempty regular graph is Maker's largest guaranteed final maximum
degree M. Breaker's largest guaranteed final minimum degree B equals d - M.
The lead bounds also cover d = 0. In that case all leads are zero.

For readers new to Lean:

* `Finset X` is the type of finite sets of elements of `X`, and `S.card` is the size of `S`.
* `insert e S` is `S` with `e` added, `S.erase e` is `S` with `e` removed, `S \ T` is the
  difference and `{f}` is the set with the one element `f`.
* `S.filter (fun e => v ∈ H e)` is the set of those `e` in `S` with `v` in `H e`.
* `(x : ℝ)` reads a natural number `x` as a real number. `Real.log` is the natural logarithm,
  `√x` is the square root of `x`, and `⌊x⌋₊` is `x` rounded down.
* `G.edgeFinset` is the edge set of the graph `G`, and `G.degree v` is the degree of `v`.
  Edges are elements of `Sym2 V`, that is, unordered pairs of vertices. `Sym2.toFinset`
  sends such a pair to the set of its members.
* `IsGreatest A m` says that `m` lies in `A` and that no element of `A` is larger.
* `[Fintype V]` says that `V` is finite. `DecidableEq` and `DecidableRel` are technical and
  restrict nothing.
-/

namespace DegreeGame
open Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-! ## The game -/

/-- The number of labels at the vertex `v` in the set `S`. -/
def degree (H : E → Finset V) (S : Finset E) (v : V) : ℕ :=
  (S.filter (fun e => v ∈ H e)).card

/-- What Breaker may take when the labels in `free` are left after Maker's move.
Breaker takes exactly one of them. If none is left, Breaker takes nothing. -/
def LegalReply (free taken : Finset E) : Prop :=
  (free = ∅ ∧ taken = ∅) ∨ ∃ f ∈ free, taken = {f}

/-- Breaker can play so that the condition `C` holds now and after every later round.
In words: `C` holds now, and for each free label `e` that Maker may take there is a
legal reply after which Breaker can again keep `C`. With no free label left, only the
condition now remains. Following these replies is a strategy for Breaker, and it works
against every play of Maker. -/
inductive BreakerKeeps (C : Finset E → Finset E → Finset E → Prop) :
    Finset E → Finset E → Finset E → Prop
  | intro {free maker breaker : Finset E}
      (now : C free maker breaker)
      (reply : E → Finset E)
      (legal : ∀ e ∈ free, LegalReply (free.erase e) (reply e))
      (later : ∀ e ∈ free,
        BreakerKeeps C (free.erase e \ reply e) (insert e maker) (breaker ∪ reply e)) :
      BreakerKeeps C free maker breaker

/-- Maker, who is to move, can force the condition `C` on the labels of Maker and of Breaker
at the end of the game. In words: the game is over and `C` holds, or Maker has a free label
`e` such that after every legal reply Maker can still force `C`. -/
inductive MakerForces (C : Finset E → Finset E → Prop) :
    Finset E → Finset E → Finset E → Prop
  | finished {maker breaker : Finset E} (holds : C maker breaker) :
      MakerForces C ∅ maker breaker
  | move {free maker breaker : Finset E} (e : E) (isFree : e ∈ free)
      (later : ∀ reply, LegalReply (free.erase e) reply →
        MakerForces C (free.erase e \ reply) (insert e maker) (breaker ∪ reply)) :
      MakerForces C free maker breaker

/-- Breaker can keep Maker's lead at most `w` at every vertex, at the start and after every
round. The lead at `v` is Maker's degree minus Breaker's degree. A last move by Maker without
a reply counts as a round. -/
def KeepsLead (H : E → Finset V) (X : Finset E) (w : ℝ) : Prop :=
  BreakerKeeps (fun _free maker breaker => ∀ v,
    (degree H maker v : ℝ) - (degree H breaker v : ℝ) ≤ w) X ∅ ∅

/-- Breaker can finish with at least `s` labels at every vertex. -/
def KeepsScore (H : E → Finset V) (X : Finset E) (s : ℝ) : Prop :=
  BreakerKeeps (fun free _maker breaker => free = ∅ → ∀ v, s ≤ (degree H breaker v : ℝ)) X ∅ ∅

/-- Maker can finish with a lead of at least `w` at some vertex. -/
def ForcesLead (H : E → Finset V) (X : Finset E) (w : ℝ) : Prop :=
  MakerForces (fun maker breaker => ∃ v,
    w ≤ (degree H maker v : ℝ) - (degree H breaker v : ℝ)) X ∅ ∅

/-- Maker can finish with at least `s` labels at some vertex. -/
def ForcesDegree (H : E → Finset V) (X : Finset E) (s : ℕ) : Prop :=
  MakerForces (fun maker _breaker => ∃ v, s ≤ degree H maker v) X ∅ ∅

/-! ## The bounds -/

/-- `min(d, 10.75 √(d L) + 73.5 L)` with `L = log (d + 1)`, for simple graphs -/
noncomputable def graphBound (d : ℕ) : ℝ :=
  min (d : ℝ) (10.75 * √(d * Real.log (d + 1)) + 73.5 * Real.log (d + 1))

/-- `min(d, 22.05 √(d L) + 285.25 L)` with `L = log ((r - 1) d + 1)`, for all boards of rank
at most `r` -/
noncomputable def boardBound (r d : ℕ) : ℝ :=
  min (d : ℝ) (22.05 * √(d * Real.log (((r : ℝ) - 1) * d + 1)) +
    285.25 * Real.log (((r : ℝ) - 1) * d + 1))

/-! ## Links to the definitions used in the proof

These lemmas are checked by Lean like everything else. You can skip them. -/

private lemma of_keeps {C : Finset E → Finset E → Finset E → Prop} {F M B : Finset E}
    (h : Half.Keeps C F M B) : BreakerKeeps C F M B := by
  induction h with
  | intro now R legal _ ih => exact .intro now R legal ih

private lemma to_keeps {C : Finset E → Finset E → Finset E → Prop} {F M B : Finset E}
    (h : BreakerKeeps C F M B) : Half.Keeps C F M B := by
  induction h with
  | intro now R legal _ ih => exact .intro now R legal ih

private lemma of_forces {C : Finset E → Finset E → Prop} {F M B : Finset E}
    (h : Half.Forces C F M B) : MakerForces C F M B := by
  induction h with
  | done win => exact .finished win
  | play e he _ ih => exact .move e he ih

private lemma to_forces {C : Finset E → Finset E → Prop} {F M B : Finset E}
    (h : MakerForces C F M B) : Half.Forces C F M B := by
  induction h with
  | finished holds => exact .done holds
  | move e he _ ih => exact .play e he ih

private lemma reach_iff (H : E → Finset V) (X : Finset E) (n : ℕ) :
    ForcesDegree H X n ↔ Half.Reach H X n := ⟨to_forces, of_forces⟩

private lemma score_iff (H : E → Finset V) (X : Finset E) (n : ℕ) :
    KeepsScore H X n ↔ Half.Score H X n := by
  refine ⟨fun h => (to_keeps h).weaken fun _ _ _ k z v => ?_,
    fun h => of_keeps (h.weaken fun _ _ _ k z v => ?_)⟩
  · exact Nat.cast_le.mp (k z v)
  · exact Nat.cast_le.mpr (k z v)

private lemma ends_eq [Fintype V] : (Half.Root.ends : Sym2 V → Finset V) = Sym2.toFinset := by
  funext e
  ext v
  simp [Half.Root.ends]

private lemma edge_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Half.degree Sym2.toFinset G.edgeFinset v = G.degree v := by
  rw [← ends_eq]
  simp [Half.degree, Half.Root.ends, ← G.incidenceFinset_eq_filter]

private lemma graph_eq (d : ℕ) : Half.Root.graphWidth d = graphBound d := by
  unfold Half.Root.graphWidth graphBound
  norm_num

private lemma board_eq {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    Half.Root.width d ((r - 1) * d + 1) = boardBound r d := by
  unfold Half.Root.width boardBound
  push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
  norm_num

private lemma small_log {d : ℕ} (hd : d ≤ 1) {x a b : ℝ} (hx : (d : ℝ) + 1 ≤ x) (ha : 0 ≤ a)
    (hb : 2 ≤ b) : (d : ℝ) ≤ min (d : ℝ) (a * √(d * Real.log x) + b * Real.log x) := by
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have l0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  refine le_min le_rfl ?_
  have s : 0 ≤ a * √(d * Real.log x) := by positivity
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · push_cast at *
    have : 0 ≤ b * Real.log x := by positivity
    linarith
  · push_cast at *
    have k : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    have : 2 * Real.log 2 ≤ b * Real.log x :=
      mul_le_mul hb k (Real.log_nonneg (by norm_num)) (by linarith)
    linarith [Real.log_two_gt_d9]

/-! ## Theorem 1: graphs -/

/-- **Theorem 1, Breaker.** Let `G` be a finite simple graph of maximum degree at most `d`.
Breaker, moving second, can keep Maker's lead at every vertex after every round at most
`min(d, 10.75 √(d L) + 73.5 L)` where `L = log (d + 1)`. -/
theorem graph_lead (d : ℕ)
    (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, G.degree v ≤ d) :
    KeepsLead Sym2.toFinset G.edgeFinset (graphBound d) := by
  rcases le_or_gt d 1 with h | h
  · refine of_keeps ((Half.Root.easy (H := Sym2.toFinset) (Y := G.edgeFinset) (d := d)
      fun v => (edge_degree G v).trans_le (hG v)).weaken fun _ _ _ k v => (k v).trans ?_)
    exact small_log h le_rfl (by norm_num) (by norm_num)
  · have k := Half.Root.degree_graph h G hG
    rw [ends_eq, graph_eq] at k
    exact of_keeps k

/-- **Theorem 1, the shorter bound.** For `d ≥ 2` the bound is at most `15.5 √(d log d)`. -/
theorem graphBound_le (d : ℕ) (hd : 2 ≤ d) : graphBound d ≤ 15.5 * √(d * Real.log d) := by
  rw [← graph_eq]
  convert Half.Root.graph_unshifted hd using 2
  norm_num

/-- **Theorem 1, regular graphs.** Let `d ≥ 1` and let `G` be a nonempty finite simple
`d`-regular graph. Let `M` be the largest degree that Maker can force at some vertex, and `B`
the largest degree that Breaker can guarantee at all vertices. They exist, `M + B = d`, and
the lead `2 M - d` is larger than `(2/5) √d` and at most `graphBound d`. -/
theorem regular_graphs (d : ℕ) (hd : 1 ≤ d)
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree d) :
    ∃ M B : ℕ,
      IsGreatest {s : ℕ | ForcesDegree Sym2.toFinset G.edgeFinset s} M ∧
      IsGreatest {s : ℕ | KeepsScore Sym2.toFinset G.edgeFinset s} B ∧
      M + B = d ∧
      2 / 5 * √d < 2 * (M : ℝ) - d ∧ 2 * (M : ℝ) - d ≤ graphBound d := by
  have reg (v : V) : Half.degree Sym2.toFinset G.edgeFinset v = d :=
    (edge_degree G v).trans (hG.degree_eq v)
  obtain ⟨M, B, hM, hB, sum⟩ := Half.regular_value reg
  refine ⟨M, B, by simpa only [reach_iff] using hM, by simpa only [score_iff] using hB, sum,
    ?_, ?_⟩
  · have low := Half.Root.Walk.average_lower G (d := d) (by omega)
      (le_of_eq (by simp [hG.degree_eq]))
    rw [ends_eq] at low
    obtain ⟨A, D, ⟨v, hv⟩, s, pos⟩ := Half.Forces.meet low
      (Half.Keeps.position hB.1 (Half.begin_play _))
    have k := s rfl v
    have t := pos.split (H := Sym2.toFinset) v
    rw [reg] at t
    have t' : (Half.degree Sym2.toFinset A v : ℝ) + Half.degree Sym2.toFinset D v = d := by
      exact_mod_cast t
    have k' : (B : ℝ) ≤ Half.degree Sym2.toFinset D v := by exact_mod_cast k
    have sum' : (M : ℝ) + B = d := by exact_mod_cast sum
    unfold Half.taken at hv
    linarith [Nat.lt_floor_add_one (2 / 5 * √(d : ℝ))]
  · have up := to_keeps (graph_lead d V G fun v => (hG.degree_eq v).le)
    obtain ⟨A, D, ⟨v, hv⟩, s, pos⟩ := Half.Forces.meet hM.1
      (Half.Keeps.position up (Half.begin_play _))
    have t := pos.split (H := Sym2.toFinset) v
    rw [reg] at t
    have t' : (Half.degree Sym2.toFinset A v : ℝ) + Half.degree Sym2.toFinset D v = d := by
      exact_mod_cast t
    have k : (Half.degree Sym2.toFinset A v : ℝ) - Half.degree Sym2.toFinset D v ≤
      graphBound d := s v
    have hv' : (M : ℝ) ≤ Half.degree Sym2.toFinset A v := by exact_mod_cast hv
    linarith

/-! ## Theorem 2: boards of rank at most `r` -/

/-- **Theorem 2, Breaker.** Let `r ≥ 2`. Each label has at most `r` vertices and each vertex
lies in at most `d` labels. Distinct labels may have equal vertex sets. Breaker can keep
Maker's lead at every vertex after every round at most `min(d, 22.05 √(d L) + 285.25 L)` where
`L = log ((r - 1) d + 1)`. -/
theorem board_lead (r d : ℕ) (hr : 2 ≤ r)
    (V E : Type) [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : E → Finset V) (X : Finset E) (rank : ∀ e ∈ X, (H e).card ≤ r)
    (deg : ∀ v, degree H X v ≤ d) :
    KeepsLead H X (boardBound r d) := by
  rcases le_or_gt d 1 with h | h
  · refine of_keeps ((Half.Root.easy (H := H) (Y := X) (d := d) deg).weaken
      fun _ _ _ k v => (k v).trans ?_)
    refine small_log h ?_ (by norm_num) (by norm_num)
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  · rw [← board_eq hr]
    exact of_keeps (Half.Root.degree_rank hr h rank deg)

/-- **Theorem 2, the shorter bound.** For `d ≥ 2` the bound is at most
`31.2 √(d log ((r - 1) d))`. -/
theorem boardBound_le (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) :
    boardBound r d ≤ 31.2 * √(d * Real.log (((r : ℝ) - 1) * d)) := by
  rw [← board_eq hr]
  convert Half.Root.rank_unshifted hr hd using 2
  · norm_num
  · push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
    rfl

/-- **Theorem 2, the rank matters.** For every `d ≥ 1` there is a board with `d` labels at each
vertex and `2 ^ (d - 1)` vertices in each label on which Maker can take all `d` labels at some
vertex. The formal statement also allows `d = 0` with no labels. -/
theorem large_rank (d : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : DecidableEq E)
      (H : E → Finset V) (X : Finset E),
      (∀ e ∈ X, (H e).card = 2 ^ (d - 1)) ∧ (∀ v, degree H X v = d) ∧
      ForcesDegree H X d := by
  refine ⟨Fin d → Bool, Fin d × Bool, inferInstance, inferInstance, inferInstance,
    Half.Root.face, univ, fun e _ => Half.Root.face_rank e, Half.Root.face_degree, ?_⟩
  refine of_forces ?_
  have h := Half.Root.face_force (d := d)
  exact h.weaken fun _ _ ⟨x, k⟩ => ⟨x, k.ge⟩

/-! ## Theorem 3: Maker's square root -/

/-- **Theorem 3.** Let `d ≥ 1` be an integer and let `G` be a nonempty finite simple graph whose
average degree is at least `d`. Maker, moving first, can finish with a lead of at least
`⌊(2/5) √d⌋ + 1` at some vertex. -/
theorem maker_lead (d : ℕ) (hd : 1 ≤ d)
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (avg : (d : ℝ) ≤ (∑ v, (G.degree v : ℝ)) / Fintype.card V) :
    ForcesLead Sym2.toFinset G.edgeFinset (⌊2 / 5 * √d⌋₊ + 1) := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have k := Half.Root.Walk.average_lower G (d := d) (by omega)
    (by rw [mul_comm]; exact (le_div_iff₀ n0).mp avg)
  rw [ends_eq] at k
  exact of_forces k

/-! ## Corollary 4: Breaker's score when only the minimum degree is known -/

/-- **Corollary 4, graphs.** Let `G` be a finite simple graph of minimum degree at least `d`,
where `d ≥ 2`. Breaker can finish with at least `(d - graphBound d) / 2` edges at every
vertex. -/
theorem graph_score (d : ℕ) (hd : 2 ≤ d)
    (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, d ≤ G.degree v) :
    KeepsScore Sym2.toFinset G.edgeFinset (((d : ℝ) - graphBound d) / 2) := by
  have h := Half.Root.minimum_simple hd (Half.Root.graph_simple G) (d := d)
    (fun v => by rw [ends_eq, edge_degree]; exact hG v)
  rw [ends_eq, graph_eq] at h
  exact of_keeps h

/-- **Corollary 4, finite case of Győrffy's Conjecture 5 (arXiv 2608.11007v1, p. 5).**
On every finite simple regular graph of degree `d ≥ 2`, Breaker can finish with at least
`d/2 - c √(d log d)` edges at every vertex with the same constant `c = 7.75`.
For `d = 1` the formula would give `1/2`, which is false for a single edge. -/
theorem conjecture_five (d : ℕ) (hd : 2 ≤ d)
    (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree d) :
    KeepsScore Sym2.toFinset G.edgeFinset ((d : ℝ) / 2 - 7.75 * √(d * Real.log d)) := by
  have h := to_keeps (graph_score d hd V G fun v => (hG.degree_eq v).ge)
  refine of_keeps (h.weaken fun _ _ _ k z v => le_trans ?_ (k z v))
  linarith [graphBound_le d hd]

/-- **Corollary 4, boards.** Let `r ≥ 2` and `d ≥ 2`. Each label has at most `r` vertices and each
vertex lies in at least `d` labels. Breaker can finish with at least `(d - boardBound r d) / 2`
labels at every vertex. -/
theorem board_score (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d)
    (V E : Type) [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : E → Finset V) (X : Finset E) (rank : ∀ e ∈ X, (H e).card ≤ r)
    (deg : ∀ v, d ≤ degree H X v) :
    KeepsScore H X (((d : ℝ) - boardBound r d) / 2) := by
  rw [← board_eq hr]
  exact of_keeps (Half.Root.minimum_rank hr hd rank deg)

/-- **Corollary 4, no more than half.** If some vertex lies in exactly `d` labels, Breaker cannot
guarantee more than `d / 2` labels at every vertex. -/
theorem score_half (d : ℕ) (V E : Type) [DecidableEq V] [DecidableEq E]
    (H : E → Finset V) (X : Finset E) (exact : ∃ v, degree H X v = d) (s : ℝ)
    (h : KeepsScore H X s) : s ≤ (d : ℝ) / 2 := by
  obtain ⟨v, hv⟩ := exact
  exact Half.score_upper (to_keeps h) hv

/-! ## Proposition 16: the limit of the method for Maker -/

/-- A potential for the target `w`, as in Section 8 of the paper: a function `P` of the lead `x`
and the number `t` of free edges at a vertex with the three conditions (23), (24) and (25). -/
structure Potential (w : ℤ) (P : ℤ → ℕ → ℝ) : Prop where
  finish : ∀ x < w, P x 0 ≤ 0
  mean : ∀ x t, P (x + 1) t + P (x - 1) t = 2 * (P x (t + 1) + 1)
  shared : ∀ x < w, ∀ t, P x (t + 2) - P x t < 2

/-- **Proposition 16.** If a potential for the target `w` satisfies `P 0 d ≥ 0`, as Maker needs
at the start on a `d`-regular graph, then `w ≤ √(3d/8) + 2`. This limits the method, not Maker. -/
theorem potential_limit (d : ℕ) (hd : 1 ≤ d) (w : ℤ) (P : ℤ → ℕ → ℝ) (potential : Potential w P)
    (start : 0 ≤ P 0 d) : (w : ℝ) ≤ √(3 * d / 8) + 2 :=
  Half.Root.Walk.limit (by omega) ⟨potential.finish, potential.mean, potential.shared⟩ start

end DegreeGame

/-! ## Axioms

`lake build` prints one line for each theorem. Each must list exactly `propext`,
`Classical.choice` and `Quot.sound`, the three standard axioms of Lean and Mathlib.
An unfinished proof would show up here as `sorryAx`. -/

#print axioms DegreeGame.graph_lead
#print axioms DegreeGame.graphBound_le
#print axioms DegreeGame.regular_graphs
#print axioms DegreeGame.board_lead
#print axioms DegreeGame.boardBound_le
#print axioms DegreeGame.large_rank
#print axioms DegreeGame.maker_lead
#print axioms DegreeGame.graph_score
#print axioms DegreeGame.conjecture_five
#print axioms DegreeGame.board_score
#print axioms DegreeGame.score_half
#print axioms DegreeGame.potential_limit

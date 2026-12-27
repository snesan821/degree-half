import Infinite.Strategy
import Statement

/-!
# The degree game on infinite graphs: the lead and short plays

`infinite_lead` is Theorem 18(a) for the rounds 1, 2, 3, ... and `infinite_transfinite` is the step from
which `FullPlay.lean` proves it for full plays. `infinite_score` and `infinite_conjecture` are Theorem 18(c).

`G` is a simple graph on any type `V` of vertices, finite or infinite. Labels are its edges.
Maker plays `a 0, a 1, ...`. Breaker's strategy `σ` sees the list of her moves so far and
names a free edge, or `none` if no edge is free. The words `makerSet`, `breakerSet`, `reply`,
`MakerLegal` and `BreakerLegal` are defined at the top of `Strategy.lean`.
`DegreeGame.graphBound d` is the number `w(d)` of the finite theorem in `Statement.lean`. -/

namespace Infinite
open scoped Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V}

/-- the number of edges of `X` at the vertex `v` -/
def deg (X : Set G.edgeSet) (v : V) : ℕ := {e | e ∈ X ∧ v ∈ e.1}.ncard

/-! ## Links to the two proof files -/

private def ends (e : G.edgeSet) : Finset V := e.1.toFinset

private lemma mem_ends (e : G.edgeSet) (v : V) : v ∈ ends e ↔ v ∈ e.1 := Sym2.mem_toFinset

private def star [G.LocallyFinite] (v : V) : Finset G.edgeSet :=
  (G.incidenceFinset v).subtype (· ∈ G.edgeSet)

private lemma mem_star [G.LocallyFinite] (e : G.edgeSet) (v : V) : e ∈ star v ↔ v ∈ e.1 := by
  simp [star, SimpleGraph.incidenceSet, e.2]

private lemma card_star [G.LocallyFinite] (v : V) : (star (G := G) v).card = G.degree v := by
  rw [star, Finset.card_subtype, Finset.filter_true_of_mem, SimpleGraph.card_incidenceFinset_eq_degree]
  intro e he
  exact G.incidenceSet_subset v (by simpa using he)

private lemma cnt_eq [G.LocallyFinite] (X : Set G.edgeSet) (v : V) : cnt star X v = deg X v := by
  unfold cnt deg
  rw [← Set.ncard_coe_finset]
  congr 1; ext e
  simp [mem_star, and_comm]

private lemma begins [G.LocallyFinite] {d : ℕ} (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d) :
    Inv (star (G := G)) (DegreeGame.graphBound d) ⟨∅, ∅, ∅, ∅⟩ := by
  have w : Half.Root.graphWidth d = DegreeGame.graphBound d := by
    unfold Half.Root.graphWidth DegreeGame.graphBound
    norm_num
  refine ⟨fun S => ?_, by simp, by simp, by simp, by simp, by simp⟩
  have k := start (star := star (G := G)) (H := ends) (fun e v => by rw [mem_star, mem_ends])
    (fun e => ?_) (fun e f h => ?_) hd (fun v => (card_star v).trans_le (hG v)) S
  · rw [w] at k
    simpa using k
  · obtain ⟨e, he⟩ := e
    induction e using Sym2.inductionOn with
    | _ i j =>
      refine ⟨i, j, G.ne_of_adj he, ?_⟩
      ext v
      rw [mem_ends]
      simp
  · apply Subtype.ext
    apply Sym2.ext
    intro v
    rw [← mem_ends, ← mem_ends, h]

/-! ## The lead -/

/-- **Lead on infinite graphs.** Let every degree of `G` be at most `d`, where `d ≥ 2`. Breaker has
a strategy that is legal and keeps Maker's lead at every vertex after every round at most `w(d)`. -/
theorem infinite_lead (d : ℕ) (hd : 2 ≤ d) (V : Type) (G : SimpleGraph V) [G.LocallyFinite]
    (hG : ∀ v, G.degree v ≤ d) :
    ∃ σ : List G.edgeSet → Option G.edgeSet, ∀ (a : ℕ → G.edgeSet) (n : ℕ), MakerLegal σ a n →
      BreakerLegal σ a n ∧
      ∀ v, (deg (makerSet a n) v : ℝ) - deg (breakerSet σ a n) v ≤ DegreeGame.graphBound d := by
  obtain ⟨σ, h⟩ := strategy (fun _ => 0) False (begins hd hG)
  refine ⟨σ, fun a n legal => ?_⟩
  obtain ⟨s, s0, h⟩ := h a
  obtain ⟨m, b, inv, bl, rounds⟩ := h n legal
  refine ⟨bl, fun v => ?_⟩
  have none (k : ℕ) (hk : k ≤ n) : (s k).I = ∅ := by
    induction k with
    | zero => exact s0
    | succ k ih => rw [(rounds k hk).near fun t => t.1, ih (by omega)]
  have := (inv.lead v).2 (none n le_rfl)
  rwa [m, b, cnt_eq, cnt_eq] at this

/-- **Play of any length.** There is a family of good positions, given by Maker's and Breaker's
sets. It contains the start, all its leads are at most `w(d)`, Breaker can return to it after every move
of Maker, and it contains every position that on each finite set of edges agrees with a good
one. The last point carries a play through limit stages. -/
theorem infinite_transfinite (d : ℕ) (hd : 2 ≤ d) (V : Type) (G : SimpleGraph V) [G.LocallyFinite]
    (hG : ∀ v, G.degree v ≤ d) :
    ∃ Good : Set G.edgeSet → Set G.edgeSet → Prop, Good ∅ ∅ ∧
      (∀ M B, Good M B → ∀ v, (deg M v : ℝ) - deg B v ≤ DegreeGame.graphBound d) ∧
      (∀ M B, Good M B → ∀ e, e ∉ M → e ∉ B →
        (∃ f, f ∉ insert e M ∧ f ∉ B ∧ Good (insert e M) (insert f B)) ∨
        ((∀ f, f ∈ insert e M ∨ f ∈ B) ∧ Good (insert e M) B)) ∧
      (∀ M B, (∀ Y : Finset G.edgeSet, ∃ M' B', Good M' B' ∧
        ∀ e ∈ Y, (e ∈ M' ↔ e ∈ M) ∧ (e ∈ B' ↔ e ∈ B)) → Good M B) := by
  let w := DegreeGame.graphBound d
  have fix {M B D} (h : Inv (star (G := G)) w ⟨M, B, D, ∅⟩) : D = B :=
    Set.Subset.antisymm (fun e he => (h.db e he).elim id (by simp)) h.bd
  refine ⟨fun M B => Inv (star (G := G)) w ⟨M, B, B, ∅⟩, begins hd hG, ?_, ?_, ?_⟩
  · intro M B h v
    have := (h.lead v).2 rfl
    rwa [cnt_eq, cnt_eq] at this
  · intro M B h e hm hb
    obtain ⟨r, D, lr, i⟩ := follow h hm hb
    obtain rfl := fix i
    rcases lr with ⟨f, rfl, x, y⟩ | ⟨rfl, x⟩
    · have : add B (some f) = insert f B := by
        ext g
        simp only [mem_add, Option.some.injEq, Set.mem_insert_iff]
        tauto
      exact .inl ⟨f, x, y, by simpa only [this] using i⟩
    · have : add B none = B := by ext g; simp [mem_add]
      refine .inr ⟨fun f => ?_, by simpa only [this] using i⟩
      by_contra! t
      exact Set.eq_empty_iff_forall_notMem.mp x f t
  · intro M B h
    refine ⟨fun S => ?_, by simp, fun _ => id, fun _ => .inl, ?_, by simp⟩
    · refine closed (fun Y => ?_) S
      obtain ⟨M', B', i, k⟩ := h Y
      exact ⟨M', B', fun S => by simpa using i.safe S, by simpa using k⟩
    · intro e hm hb
      obtain ⟨M', B', i, k⟩ := h {e}
      have k := k e (Finset.mem_singleton_self e)
      exact i.disj e (k.1.2 hm) (k.2.2 hb)

/-! ## The final score -/

/-- **Score on infinite graphs, after infinitely many rounds.** Let `G` have countably many
vertices and all degrees equal to `d ≥ 2`. Breaker has a strategy such that in every infinite
legal play his moves are legal, the lead never exceeds `w(d) + 2`, every edge is taken at some
time, and in the end he has at least `(d - w(d)) / 2 - 1` edges at every vertex. -/
theorem infinite_score (d : ℕ) (hd : 2 ≤ d) (V : Type) [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (hG : G.IsRegularOfDegree d) :
    ∃ σ : List G.edgeSet → Option G.edgeSet, ∀ a : ℕ → G.edgeSet, (∀ n, MakerLegal σ a n) →
      (∀ n, BreakerLegal σ a n) ∧
      (∀ n v, (deg (makerSet a n) v : ℝ) - deg (breakerSet σ a n) v ≤ DegreeGame.graphBound d + 2) ∧
      (∀ e, ∃ n, e ∈ makerSet a n ∨ e ∈ breakerSet σ a n) ∧
      ∀ v, ((d : ℝ) - DegreeGame.graphBound d) / 2 - 1 ≤ deg {e | ∃ n, e ∈ breakerSet σ a n} v := by
  have : Countable (Sym2 V) :=
    Function.Surjective.countable (f := fun p : V × V => s(p.1, p.2)) Sym2.mk_surjective
  obtain ⟨enc, henc⟩ := exists_injective_nat G.edgeSet
  obtain ⟨σ, h⟩ := strategy enc True (begins hd fun v => (hG.degree_eq v).le)
  refine ⟨σ, fun a legal => ?_⟩
  obtain ⟨s, _, h⟩ := h a
  have lead (n v) : (deg (makerSet a n) v : ℝ) - deg (breakerSet σ a n) v ≤
      DegreeGame.graphBound d + 2 := by
    obtain ⟨m, b, inv, _⟩ := h n (legal n)
    have := (inv.lead v).1
    rwa [m, b, cnt_eq, cnt_eq] at this
  have full : ∀ e, ∃ n, e ∈ makerSet a n ∨ e ∈ breakerSet σ a n := by
    refine exhausts henc (s := s) (star := star) (w := DegreeGame.graphBound d) (fun e => ?_) (fun n => ?_) legal
    · refine (ends e).finite_toSet.subset fun v hv => ?_
      exact (mem_ends e v).2 ((mem_star e v).1 hv)
    · exact ⟨(h n (legal n)).1, (h n (legal n)).2.1, (h (n+1) (legal (n+1))).2.2.2.2 n n.lt_succ_self⟩
  refine ⟨fun n => (h n (legal n)).2.2.2.1, lead, full, fun v => ?_⟩
  choose N hN using full
  let n := (star (G := G) v).sup N
  have all : (star (G := G) v).card ≤ cnt star (makerSet a n) v + cnt star (breakerSet σ a n) v := by
    refine (Finset.card_le_card fun e he => ?_).trans (Finset.card_union_le _ _)
    have l : N e ≤ n := Finset.le_sup he
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases hN e with ⟨k, x, y⟩ | ⟨k, x, y⟩
    · exact .inl ⟨he, k, x.trans_le l, y⟩
    · exact .inr ⟨he, k, x.trans_le l, y⟩
  rw [card_star, hG.degree_eq, cnt_eq, cnt_eq] at all
  have all : (d : ℝ) ≤ deg (makerSet a n) v + deg (breakerSet σ a n) v := by exact_mod_cast all
  have up : deg (breakerSet σ a n) v ≤ deg {e | ∃ n, e ∈ breakerSet σ a n} v := by
    rw [← cnt_eq, ← cnt_eq]
    refine Finset.card_le_card fun e he => ?_
    obtain ⟨x, y⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨x, n, y⟩
  have up : (deg (breakerSet σ a n) v : ℝ) ≤ deg {e | ∃ n, e ∈ breakerSet σ a n} v := by
    exact_mod_cast up
  linarith [lead n v]

/-- The number in `infinite_score` is at least `d/2 - 8 √(d log d)`. -/
theorem score_constant (d : ℕ) (hd : 2 ≤ d) :
    min 0 ((d : ℝ) / 2 - 8 * √(d * Real.log d)) = (d : ℝ) / 2 - 8 * √(d * Real.log d) ∨
    (d : ℝ) / 2 - 8 * √(d * Real.log d) ≤ ((d : ℝ) - DegreeGame.graphBound d) / 2 - 1 := by
  have d2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rcases le_or_gt d 16 with h | h
  · left
    apply min_eq_right
    have d16 : (d : ℝ) ≤ 16 := by exact_mod_cast h
    have l : 0.69 ≤ Real.log d :=
      (by linarith [Real.log_two_gt_d9] : (0.69 : ℝ) ≤ Real.log 2).trans (Real.log_le_log (by norm_num) d2)
    have : (1 : ℝ) ≤ √(d * Real.log d) := Real.one_le_sqrt.mpr (by nlinarith)
    linarith
  · right
    have d17 : (17 : ℝ) ≤ d := by exact_mod_cast h
    have l : 1 ≤ Real.log d := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have : (4 : ℝ) ≤ √(d * Real.log d) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith [DegreeGame.graphBound_le d hd]

/-- **Conjecture 5 for countable infinite graphs**, with the constant `8`, when the game stops after
infinitely many rounds and only edges that Breaker really took count. -/
theorem infinite_conjecture (d : ℕ) (hd : 2 ≤ d) (V : Type) [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (hG : G.IsRegularOfDegree d) :
    ∃ σ : List G.edgeSet → Option G.edgeSet, ∀ a : ℕ → G.edgeSet, (∀ n, MakerLegal σ a n) →
      (∀ n, BreakerLegal σ a n) ∧
      ∀ v, (d : ℝ) / 2 - 8 * √(d * Real.log d) ≤ deg {e | ∃ n, e ∈ breakerSet σ a n} v := by
  obtain ⟨σ, h⟩ := infinite_score d hd V G hG
  refine ⟨σ, fun a legal => ⟨(h a legal).1, fun v => ?_⟩⟩
  rcases score_constant d hd with k | k
  · exact (min_eq_right_iff.mp k).trans (Nat.cast_nonneg _)
  · exact k.trans ((h a legal).2.2.2 v)

end
end Infinite

#print axioms Infinite.infinite_lead
#print axioms Infinite.infinite_transfinite
#print axioms Infinite.infinite_score
#print axioms Infinite.infinite_conjecture

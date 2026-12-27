import Infinite.FreeEdges

/-!
# Full plays: Theorem 18(a), (b) and the first half of (d)

A full play goes on after its first infinitely many rounds, and after every later limit, until
no edge is free. Maker moves first after a limit, where both players keep all they have.
Breaker's strategy `σ` sees only the position `M`, `B` and the edge `e` that Maker has just taken. -/

namespace Infinite
open scoped Classical
noncomputable section

section general
variable {E : Type}

/-- The positions between rounds of all full plays against `σ`. At a limit the position is the union
of a chain of earlier ones. So every play whose rounds are numbered by ordinals is covered. -/
inductive FullPlay (σ : Set E → Set E → E → Option E) : Set E → Set E → Prop
  | start : FullPlay σ ∅ ∅
  | round {M B : Set E} (before : FullPlay σ M B) (e : E) (hm : e ∉ M) (hb : e ∉ B) :
      FullPlay σ (insert e M) (add B (σ M B e))
  | limit (C : Set (Set E × Set E)) (nonempty : C.Nonempty)
      (chain : ∀ p ∈ C, ∀ q ∈ C, p.1 ⊆ q.1 ∧ p.2 ⊆ q.2 ∨ q.1 ⊆ p.1 ∧ q.2 ⊆ p.2)
      (before : ∀ p ∈ C, FullPlay σ p.1 p.2) :
      FullPlay σ {e | ∃ p ∈ C, e ∈ p.1} {e | ∃ p ∈ C, e ∈ p.2}

/-- Breaker's reply to `e` is one free edge, or nothing if no edge is free. -/
def LegalAt (σ : Set E → Set E → E → Option E) (M B : Set E) (e : E) : Prop :=
  (∃ f, σ M B e = some f ∧ f ∉ insert e M ∧ f ∉ B) ∨
    (σ M B e = none ∧ ∀ f, f ∈ insert e M ∨ f ∈ B)

/-- On finitely many edges the union of a chain agrees with one of its members. -/
lemma chain_agrees {C : Set (Set E × Set E)} (ne : C.Nonempty)
    (chain : ∀ p ∈ C, ∀ q ∈ C, p.1 ⊆ q.1 ∧ p.2 ⊆ q.2 ∨ q.1 ⊆ p.1 ∧ q.2 ⊆ p.2) (Y : Finset E) :
    ∃ p ∈ C, ∀ e ∈ Y, (e ∈ p.1 ↔ ∃ q ∈ C, e ∈ q.1) ∧ (e ∈ p.2 ↔ ∃ q ∈ C, e ∈ q.2) := by
  suffices ∃ p ∈ C, ∀ e ∈ Y, ((∃ q ∈ C, e ∈ q.1) → e ∈ p.1) ∧ ((∃ q ∈ C, e ∈ q.2) → e ∈ p.2) by
    obtain ⟨p, hp, h⟩ := this
    exact ⟨p, hp, fun e he => ⟨⟨fun k => ⟨p, hp, k⟩, (h e he).1⟩, ⟨fun k => ⟨p, hp, k⟩, (h e he).2⟩⟩⟩
  have join {p q} (hp : p ∈ C) (hq : q ∈ C) :
      ∃ r ∈ C, p.1 ⊆ r.1 ∧ p.2 ⊆ r.2 ∧ q.1 ⊆ r.1 ∧ q.2 ⊆ r.2 := by
    rcases chain p hp q hq with h | h
    · exact ⟨q, hq, h.1, h.2, subset_rfl, subset_rfl⟩
    · exact ⟨p, hp, subset_rfl, subset_rfl, h.1, h.2⟩
  induction Y using Finset.induction_on with
  | empty => exact ⟨ne.some, ne.some_mem, by simp⟩
  | insert a Y _ ih =>
    obtain ⟨p, hp, h⟩ := ih
    obtain ⟨q, hq, ha⟩ : ∃ q ∈ C, (∃ r ∈ C, a ∈ r.1) → a ∈ q.1 := by
      by_cases k : ∃ r ∈ C, a ∈ r.1
      · exact ⟨k.choose, k.choose_spec.1, fun _ => k.choose_spec.2⟩
      · exact ⟨p, hp, fun t => absurd t k⟩
    obtain ⟨r, hr, hb⟩ : ∃ q ∈ C, (∃ r ∈ C, a ∈ r.2) → a ∈ q.2 := by
      by_cases k : ∃ r ∈ C, a ∈ r.2
      · exact ⟨k.choose, k.choose_spec.1, fun _ => k.choose_spec.2⟩
      · exact ⟨p, hp, fun t => absurd t k⟩
    obtain ⟨s, hs, ps1, ps2, qs1, -⟩ := join hp hq
    obtain ⟨t, ht, st1, st2, -, rt2⟩ := join hs hr
    refine ⟨t, ht, fun e he => ?_⟩
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨fun k => st1 (qs1 (ha k)), fun k => rt2 (hb k)⟩
    · exact ⟨fun k => st1 (ps1 ((h e he).1 k)), fun k => st2 (ps2 ((h e he).2 k))⟩

/-- A family of positions that Breaker can always return to, and that is closed under limits, gives
one strategy for full plays. -/
theorem positional {Good : Set E → Set E → Prop} (begins : Good ∅ ∅)
    (step : ∀ M B, Good M B → ∀ e, e ∉ M → e ∉ B →
      (∃ f, f ∉ insert e M ∧ f ∉ B ∧ Good (insert e M) (insert f B)) ∨
      ((∀ f, f ∈ insert e M ∨ f ∈ B) ∧ Good (insert e M) B))
    (closed : ∀ M B, (∀ Y : Finset E, ∃ M' B', Good M' B' ∧
      ∀ e ∈ Y, (e ∈ M' ↔ e ∈ M) ∧ (e ∈ B' ↔ e ∈ B)) → Good M B) :
    ∃ σ : Set E → Set E → E → Option E, ∀ M B, FullPlay σ M B →
      (∀ e, e ∉ M → e ∉ B → LegalAt σ M B e) ∧ (∀ e ∈ M, e ∉ B) ∧ Good M B := by
  have ex (M B : Set E) (e : E) : ∃ r : Option E, Good M B → e ∉ M → e ∉ B →
      ((∃ f, r = some f ∧ f ∉ insert e M ∧ f ∉ B) ∨ (r = none ∧ ∀ f, f ∈ insert e M ∨ f ∈ B)) ∧
      Good (insert e M) (add B r) := by
    by_cases k : Good M B ∧ e ∉ M ∧ e ∉ B
    · rcases step M B k.1 e k.2.1 k.2.2 with ⟨f, x, y, g⟩ | ⟨x, g⟩
      · refine ⟨some f, fun _ _ _ => ⟨.inl ⟨f, rfl, x, y⟩, ?_⟩⟩
        have : add B (some f) = insert f B := by
          ext g
          simp only [mem_add, Option.some.injEq, Set.mem_insert_iff]
          tauto
        rwa [this]
      · refine ⟨none, fun _ _ _ => ⟨.inr ⟨rfl, x⟩, ?_⟩⟩
        have : add B none = B := by ext g; simp [mem_add]
        rwa [this]
    · exact ⟨none, fun a b c => absurd ⟨a, b, c⟩ k⟩
  choose σ hσ using ex
  refine ⟨σ, fun M B play => ?_⟩
  suffices (∀ e ∈ M, e ∉ B) ∧ Good M B from ⟨fun e hm hb => (hσ M B e this.2 hm hb).1, this⟩
  induction play with
  | start => exact ⟨by simp, begins⟩
  | @round M B _ e hm hb ih =>
    obtain ⟨legal, good⟩ := hσ M B e ih.2 hm hb
    refine ⟨fun g hg k => ?_, good⟩
    rcases k with k | k
    · rcases hg with rfl | hg
      · exact hb k
      · exact ih.1 g hg k
    · rcases legal with ⟨f, x, y, _⟩ | ⟨x, _⟩
      · exact y (Option.some.inj (x.symm.trans k) ▸ hg)
      · simp [x] at k
  | limit C ne chain _ ih =>
    constructor
    · rintro e hm hb
      obtain ⟨p, hp, h⟩ := chain_agrees ne chain {e}
      have h := h e (Finset.mem_singleton_self e)
      exact (ih p hp).1 e (h.1.2 hm) (h.2.2 hb)
    · refine closed _ _ fun Y => ?_
      obtain ⟨p, hp, h⟩ := chain_agrees ne chain Y
      exact ⟨p.1, p.2, (ih p hp).2, h⟩

/-- Against every strategy some full play uses up all edges. So the results about final positions
below are not empty. -/
theorem full_play_ends (σ : Set E → Set E → E → Option E) :
    ∃ M B, FullPlay σ M B ∧ ∀ e, e ∈ M ∨ e ∈ B := by
  have : Nonempty {p : Set E × Set E // FullPlay σ p.1 p.2} := ⟨⟨(∅, ∅), .start⟩⟩
  obtain ⟨m, hm⟩ := zorn_le_nonempty (α := {p : Set E × Set E // FullPlay σ p.1 p.2})
    fun C chain ne => by
      refine ⟨⟨({e | ∃ p ∈ Subtype.val '' C, e ∈ p.1}, {e | ∃ p ∈ Subtype.val '' C, e ∈ p.2}),
        .limit (Subtype.val '' C) (ne.image _) ?_ ?_⟩, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
        exact (chain.total hp hq).imp (fun h => h) (fun h => h)
      · rintro _ ⟨p, _, rfl⟩
        exact p.2
      · intro p hp
        exact ⟨fun e he => ⟨p, ⟨p, hp, rfl⟩, he⟩, fun e he => ⟨p, ⟨p, hp, rfl⟩, he⟩⟩
  refine ⟨m.1.1, m.1.2, m.2, fun e => ?_⟩
  by_contra! k
  have le : m ≤ ⟨(insert e m.1.1, add m.1.2 (σ m.1.1 m.1.2 e)), .round m.2 e k.1 k.2⟩ :=
    ⟨Set.subset_insert _ _, fun _ h => .inl h⟩
  exact k.1 ((hm le).1 (Set.mem_insert _ _))

end general

/-! ## Theorem 18(a) and (b) -/

/-- **Lead in full plays.** Let every degree of `G` be at most `d`, where `d ≥ 2`. Breaker has a
strategy with legal replies that keeps Maker's lead at every vertex at most `w(d)` after every round of
every full play. -/
theorem full_lead (d : ℕ) (hd : 2 ≤ d) (V : Type) (G : SimpleGraph V) [G.LocallyFinite]
    (hG : ∀ v, G.degree v ≤ d) :
    ∃ σ : Set G.edgeSet → Set G.edgeSet → G.edgeSet → Option G.edgeSet, ∀ M B, FullPlay σ M B →
      (∀ e, e ∉ M → e ∉ B → LegalAt σ M B e) ∧ (∀ e ∈ M, e ∉ B) ∧
      ∀ v, (deg M v : ℝ) - deg B v ≤ DegreeGame.graphBound d := by
  obtain ⟨Good, begins, lead, step, closed⟩ := infinite_transfinite d hd V G hG
  obtain ⟨σ, h⟩ := positional begins step closed
  exact ⟨σ, fun M B p => ⟨(h M B p).1, (h M B p).2.1, lead M B (h M B p).2.2⟩⟩

private lemma finite_at {V : Type} {G : SimpleGraph V} [G.LocallyFinite] (v : V) :
    {e : G.edgeSet | v ∈ e.1}.Finite := by
  refine Set.Finite.of_finite_image (f := Subtype.val)
    ((G.incidenceFinset v).finite_toSet.subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨e, he, rfl⟩
  simpa [SimpleGraph.incidenceSet, e.2] using he

private lemma degree_eq {V : Type} {G : SimpleGraph V} [G.LocallyFinite] (v : V) :
    {e : G.edgeSet | v ∈ e.1}.ncard = G.degree v := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
    ← SimpleGraph.card_incidenceFinset_eq_degree, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp only [Set.mem_image, Set.mem_ofPred_eq, SimpleGraph.coe_incidenceFinset,
    SimpleGraph.incidenceSet]
  exact ⟨fun ⟨x, a, b⟩ => b ▸ ⟨x.2, a⟩, fun ⟨a, b⟩ => ⟨⟨e, a⟩, b, rfl⟩⟩

/-- **Score in full plays.** Let `G` be `d`-regular with `d ≥ 2`, with any number of vertices. Breaker
has a strategy with legal replies such that Maker never has more than `d/2 + 7.75 √(d log d)` edges
at a vertex, and Breaker has at least `d/2 - 7.75 √(d log d)` at every vertex once no edge is free. -/
theorem full_score (d : ℕ) (hd : 2 ≤ d) (V : Type) (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsRegularOfDegree d) :
    ∃ σ : Set G.edgeSet → Set G.edgeSet → G.edgeSet → Option G.edgeSet, ∀ M B, FullPlay σ M B →
      (∀ e, e ∉ M → e ∉ B → LegalAt σ M B e) ∧
      (∀ v, (deg M v : ℝ) ≤ d / 2 + 7.75 * √(d * Real.log d)) ∧
      ((∀ e, e ∈ M ∨ e ∈ B) → ∀ v, (d : ℝ) / 2 - 7.75 * √(d * Real.log d) ≤ deg B v) := by
  obtain ⟨σ, h⟩ := full_lead d hd V G fun v => (hG.degree_eq v).le
  refine ⟨σ, fun M B p => ?_⟩
  obtain ⟨legal, disj, lead⟩ := h M B p
  have w := DegreeGame.graphBound_le d hd
  have union (v : V) : deg M v + deg B v = {e : G.edgeSet | (e ∈ M ∨ e ∈ B) ∧ v ∈ e.1}.ncard := by
    unfold deg
    rw [← Set.ncard_union_eq ?_ ((finite_at v).subset fun _ h => h.2)
      ((finite_at v).subset fun _ h => h.2)]
    · congr 1; ext e; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
    · exact Set.disjoint_left.mpr fun e a b => disj e a.1 b.1
  refine ⟨legal, fun v => ?_, fun all v => ?_⟩
  · have : deg M v + deg B v ≤ d := by
      rw [union, ← hG.degree_eq v, ← degree_eq]
      exact Set.ncard_le_ncard (fun _ h => h.2) (finite_at v)
    have : (deg M v : ℝ) + deg B v ≤ d := by exact_mod_cast this
    linarith [lead v]
  · have : deg M v + deg B v = d := by
      rw [union, ← hG.degree_eq v, ← degree_eq]
      congr 1; ext e
      exact and_iff_right (all e)
    have : (deg M v : ℝ) + deg B v = d := by exact_mod_cast this
    linarith [lead v]

/-! ## Theorem 18(d), full plays -/

/-- the edge of copy `i` with the label `k` of `K₄` -/
def lab (i : ℕ) : Fin 6 → copies.edgeSet :=
  ![edge i 0 1 (by decide), edge i 0 2 (by decide), edge i 0 3 (by decide),
    edge i 1 2 (by decide), edge i 1 3 (by decide), edge i 2 3 (by decide)]

lemma lab_eq {i j : ℕ} {k l : Fin 6} : lab i k = lab j l ↔ i = j ∧ k = l := by
  fin_cases k <;> fin_cases l <;> simp [lab, edge_eq]

lemma lab_mem {i : ℕ} {k : Fin 6} {z : Fin 4} : (i,z) ∈ (lab i k).1 ↔ z ∈ k4 k := by
  fin_cases k <;> simp [lab, k4, mem_edge]

lemma is_lab (e : copies.edgeSet) : ∃ i k, e = lab i k := by
  obtain ⟨i, x, y, h, rfl⟩ := is_edge e
  refine ⟨i, ?_⟩
  obtain ⟨k, hk⟩ := (by decide : ∀ x y : Fin 4, x ≠ y → ∃ k : Fin 6, k4 k = {x, y}) x y h
  refine ⟨k, Subtype.ext (Sym2.ext fun ⟨j, z⟩ => ?_)⟩
  by_cases ij : j = i
  · subst ij
    rw [lab_mem, hk, mem_edge]
    simp
  · refine ⟨fun t => absurd (mem_edge.mp t).1 ij, fun t => absurd ?_ ij⟩
    obtain ⟨a, b, c, e⟩ : ∃ a b c, lab i k = edge i a b c := by
      fin_cases k
      exacts [⟨0, 1, by decide, rfl⟩, ⟨0, 2, by decide, rfl⟩, ⟨0, 3, by decide, rfl⟩,
        ⟨1, 2, by decide, rfl⟩, ⟨1, 3, by decide, rfl⟩, ⟨2, 3, by decide, rfl⟩]
    exact (mem_edge.mp (e ▸ t)).1

/-- the labels in copy `i` of the edges in `X` -/
def trace (i : ℕ) (X : Set copies.edgeSet) : Finset (Fin 6) := Finset.univ.filter (lab i · ∈ X)

lemma mem_trace {i : ℕ} {X : Set copies.edgeSet} {k : Fin 6} : k ∈ trace i X ↔ lab i k ∈ X := by
  simp [trace]

lemma trace_insert {i j : ℕ} {k : Fin 6} {X : Set copies.edgeSet} :
    trace j (insert (lab i k) X) = if j = i then insert k (trace j X) else trace j X := by
  ext l
  split <;> simp_all [mem_trace, lab_eq]

/-- Copy `i` can still be finished with an edge of Breaker at every vertex. -/
def Fine (M B : Set copies.edgeSet) (i : ℕ) : Prop :=
  ∃ n, search n (Finset.univ \ (trace i M ∪ trace i B)) (trace i B) = true

/-- **Full plays on copies of `K₄`.** On infinitely many disjoint copies of `K₄` Breaker has a strategy
with legal replies that leaves him at least one edge at every vertex once no edge is free. -/
theorem full_copies :
    ∃ σ : Set copies.edgeSet → Set copies.edgeSet → copies.edgeSet → Option copies.edgeSet,
      ∀ M B, FullPlay σ M B →
        (∀ e, e ∉ M → e ∉ B → LegalAt σ M B e) ∧
        ((∀ e, e ∈ M ∨ e ∈ B) → ∀ v, 1 ≤ deg B v) := by
  suffices h : ∃ σ : Set copies.edgeSet → Set copies.edgeSet → copies.edgeSet → Option copies.edgeSet,
      ∀ M B, FullPlay σ M B → (∀ e, e ∉ M → e ∉ B → LegalAt σ M B e) ∧ (∀ e ∈ M, e ∉ B) ∧
        ∀ i, Fine M B i by
    obtain ⟨σ, h⟩ := h
    refine ⟨σ, fun M B p => ⟨(h M B p).1, fun all v => ?_⟩⟩
    obtain ⟨i, z⟩ := v
    obtain ⟨n, hn⟩ := (h M B p).2.2 i
    have e : Finset.univ \ (trace i M ∪ trace i B) = ∅ := by
      ext k
      simpa [mem_trace, not_or, imp_iff_not_or] using all (lab i k)
    rw [e] at hn
    cases n with
    | succ n => simp [search] at hn
    | zero =>
      have one := (of_decide_eq_true hn).2 z
      obtain ⟨k, hk⟩ := Finset.card_pos.mp one
      obtain ⟨a, b⟩ := Finset.mem_filter.mp hk
      exact (Set.ncard_pos ((finite_at (i,z)).subset fun _ h => h.2)).mpr
        ⟨lab i k, mem_trace.mp a, lab_mem.mpr b⟩
  refine positional (Good := fun M B => ∀ i, Fine M B i) ?_ ?_ ?_
  · intro i
    refine ⟨3, ?_⟩
    have : trace i ∅ = ∅ := by ext k; simp [mem_trace]
    rw [this]
    decide +kernel
  · intro M B good e hm hb
    obtain ⟨i, k, rfl⟩ := is_lab e
    obtain ⟨n, hn⟩ := good i
    have free : k ∈ Finset.univ \ (trace i M ∪ trace i B) := by simp [mem_trace, hm, hb]
    cases n with
    | zero =>
      rw [(of_decide_eq_true hn).1] at free
      simp at free
    | succ n =>
      simp only [search, Bool.and_eq_true, decide_eq_true_eq] at hn
      obtain ⟨f, hf, hn⟩ := hn.2 k free
      have hf' : f ≠ k ∧ lab i f ∉ M ∧ lab i f ∉ B := by simpa [mem_trace] using hf
      refine .inl ⟨lab i f, ?_, hf'.2.2, fun j => ?_⟩
      · rintro (t | t)
        · exact hf'.1 (lab_eq.mp t).2
        · exact hf'.2.1 t
      · unfold Fine
        rw [trace_insert, trace_insert]
        by_cases ij : j = i
        · subst ij
          refine ⟨n, ?_⟩
          simp only [ite_true]
          convert hn using 2
          · ext l
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase,
              Finset.mem_singleton, Finset.mem_univ]
            tauto
          · ext l
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            tauto
        · simp only [ij, ite_false]
          exact good j
  · intro M B close i
    obtain ⟨M', B', good, same⟩ := close (Finset.univ.image (lab i))
    have a : trace i M' = trace i M := by
      ext k
      rw [mem_trace, mem_trace]
      exact (same _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))).1
    have b : trace i B' = trace i B := by
      ext k
      rw [mem_trace, mem_trace]
      exact (same _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))).2
    obtain ⟨n, hn⟩ := good i
    exact ⟨n, by rwa [a, b] at hn⟩

end
end Infinite

#print axioms Infinite.full_play_ends
#print axioms Infinite.full_lead
#print axioms Infinite.full_score
#print axioms Infinite.full_copies
